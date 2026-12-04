import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c2271M : Machine 4 := unpackMachine4 8523847397
noncomputable def c2271t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cc30cffc0cff00ecc0cc0c330ccc8f032fc0c800f1000c0030cf00c803f2
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2271t⟩
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 2) c2271t.values = true := by
  decide +kernel
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 8527047397
noncomputable def c2272t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3cc30cffc0cfc0333c0cc0c3300fcbf0320ccc800f1000c0030ccc0cbf00e
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2272t⟩
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 2) c2272t.values = true := by
  decide +kernel
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 8533447397
noncomputable def c2273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8c32f0c8f32f03030c00c000c30300f1
noncomputable def c2273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0f333c00f303fc0ff0cff33f03bf0e00cfcf3
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2273t⟩
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tl.values = true := by
  decide +kernel
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tr.values = true := by
  decide +kernel
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 8539847397
noncomputable def c2274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc800efccbc323ccbcf200c830c03c4c0c00c000cf030c32
noncomputable def c2274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0f333cc0ff3cc00ff03fc333ccc033f03bf0e30cff33
noncomputable def c2274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2274tl c2274tr
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2274t⟩
theorem c2274tl_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tl.values = true := by
  decide +kernel
theorem c2274tr_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274tr.values = true := by
  decide +kernel
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2274tl c2274tr (by decide +kernel) c2274tl_closed c2274tr_closed
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 8543047397
noncomputable def c2275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8c32f0c8f32f03030c00c000c30300f1
noncomputable def c2275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0f333c00f303fc0ff0cff33f03bf0e00cfcf3
noncomputable def c2275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2275tl c2275tr
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2275t⟩
theorem c2275tl_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tl.values = true := by
  decide +kernel
theorem c2275tr_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275tr.values = true := by
  decide +kernel
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2275tl c2275tr (by decide +kernel) c2275tl_closed c2275tr_closed
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 8555847397
noncomputable def c2276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8c32f0c8f32f03030c00c000c30300f1
noncomputable def c2276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0f333c00f303fc0ff0cff33f0fbf3e00cfcf3
noncomputable def c2276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2276tl c2276tr
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2276t⟩
theorem c2276tl_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tl.values = true := by
  decide +kernel
theorem c2276tr_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276tr.values = true := by
  decide +kernel
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2276tl c2276tr (by decide +kernel) c2276tl_closed c2276tr_closed
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 8559047397
noncomputable def c2277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f32f3c8c32f0c8f32f03030c00c000c30300f1
noncomputable def c2277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0f333c00f303fc0ff0cff33f0fbf3e00cfcf3
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2277t⟩
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tl.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tr.values = true := by
  decide +kernel
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 8565447397
noncomputable def c2278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3cbc3203c4c323cc830c3330c0c00c000cf033ccc
noncomputable def c2278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0f333c30f303fc0f3c3ff33f3cc033f0fbf3ef0cc00f
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2278t⟩
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  decide +kernel
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 8571847397
noncomputable def c2279tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f0cfc33c0c00c000c303030c
noncomputable def c2279tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbff2f0fbcf2f0c8f32fcc83f2
noncomputable def c2279tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2279tll c2279tlr
noncomputable def c2279trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc33fccfffef3f83fe3ff8033
noncomputable def c2279trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0f003cc0ff03cccf
noncomputable def c2279tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2279trl c2279trr
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2279t⟩
theorem c2279tll_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tll.values = true := by
  decide +kernel
theorem c2279tlr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tlr.values = true := by
  decide +kernel
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2279tll c2279tlr (by decide +kernel) c2279tll_closed c2279tlr_closed
theorem c2279trl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279trl.values = true := by
  decide +kernel
theorem c2279trr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279trr.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2279trl c2279trr (by decide +kernel) c2279trl_closed c2279trr_closed
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 8575047397
noncomputable def c2280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f32f3cbc3203c4c323cc830c3c30c0c00c000cf033f0c
noncomputable def c2280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf303fc0ffc3ff33f3cc033f0fbf3ef0cc00f
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2280t⟩
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tl.values = true := by
  decide +kernel
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tr.values = true := by
  decide +kernel
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 8578247397
noncomputable def c2281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303c43f200cfc0c00c000c303030c
noncomputable def c2281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc0ffc3c00f3ccff33f3ccc0f
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2281t⟩
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tl.values = true := by
  decide +kernel
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tr.values = true := by
  decide +kernel
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 7695071437
noncomputable def c2282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc80ce003c0f100c0cf00cf03cd
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2282t⟩
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  decide +kernel
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 7938311437
noncomputable def c2283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd0cf00f10334cf000c0c303cc0ff0
noncomputable def c2283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfc33cccfcf3f00f0fc8cc33f0f30f
noncomputable def c2283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2283tl c2283tr
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2283t⟩
theorem c2283tl_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tl.values = true := by
  decide +kernel
theorem c2283tr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tr.values = true := by
  decide +kernel
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2283tl c2283tr (by decide +kernel) c2283tl_closed c2283tr_closed
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 7874319437
noncomputable def c2284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf0fc83cd03c830303c403c0cf0cf000c0c303fc00cd
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2284t⟩
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  decide +kernel
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 8514319437
noncomputable def c2285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4ccd30f033c3cf3cf03fc3f3000c3c3033c3ff0
noncomputable def c2285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33c333f03c3f23f34cf23fc830f
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2285t⟩
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tl.values = true := by
  decide +kernel
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tr.values = true := by
  decide +kernel
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 8578319437
noncomputable def c2286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4ccd30f033c3cf3cf03fc3f3000c3c3033c3ff0
noncomputable def c2286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33cff3f03c3333f343f233cc30f
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2286t⟩
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tl.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tr.values = true := by
  decide +kernel
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 7711143437
noncomputable def c2287tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3c33c0ff000f0f3000c0c30f0c3f30
noncomputable def c2287tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7ff130f40f10cf3c31fcc7cf1
noncomputable def c2287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2287tll c2287tlr
noncomputable def c2287trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8ffdfff7cfdfcf40fd33f43fd
noncomputable def c2287trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3ff0f333c30ff338fceff38f0f
noncomputable def c2287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2287trl c2287trr
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2287t⟩
theorem c2287tll_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tll.values = true := by
  decide +kernel
theorem c2287tlr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tlr.values = true := by
  decide +kernel
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2287tll c2287tlr (by decide +kernel) c2287tll_closed c2287tlr_closed
theorem c2287trl_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287trl.values = true := by
  decide +kernel
theorem c2287trr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287trr.values = true := by
  decide +kernel
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2287trl c2287trr (by decide +kernel) c2287trl_closed c2287trr_closed
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 7743143437
noncomputable def c2288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3df3c7ff1fcc7f3cf0c40f10cf0ff0ffc0cf000c0330f3c0f3c
noncomputable def c2288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cffefff83cf33fbffd0fc83fd33f7cfd3ff7cfe
noncomputable def c2288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c2288tl c2288tr
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2288t⟩
theorem c2288tl_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tl.values = true := by
  decide +kernel
theorem c2288tr_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288tr.values = true := by
  decide +kernel
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c2288tl c2288tr (by decide +kernel) c2288tl_closed c2288tr_closed
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 7746399437
noncomputable def c2289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfcfcf00fc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c2289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf0f0fffd0fc8ccf0ff4cfdf3f7ffc0ff0ffc03c4ffd
noncomputable def c2289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2289tl c2289tr
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2289t⟩
theorem c2289tl_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tl.values = true := by
  decide +kernel
theorem c2289tr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tr.values = true := by
  decide +kernel
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2289tl c2289tr (by decide +kernel) c2289tl_closed c2289tr_closed
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 8386399437
noncomputable def c2290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c2290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf0fc83f30f3c3fd3ff4cfdfff00f1f3f7ffd
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2290t⟩
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tl.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tr.values = true := by
  decide +kernel
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 7688679457
noncomputable def c2291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc83ce003ccf100c033c03c40cd
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2291t⟩
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  decide +kernel
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 7755847457
noncomputable def c2292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cccf00380ce0f38cf100c833c00c303003c43f2
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2292t⟩
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  decide +kernel
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 7819847457
noncomputable def c2293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c83f2f3c70f133c4032f0c4f3cc0c433c00c0c3cccf00f1
noncomputable def c2293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc03cf38fcef03f0ce333b00e3fc800e03383ce
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2293t⟩
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tl.values = true := by
  decide +kernel
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tr.values = true := by
  decide +kernel
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 7947847457
noncomputable def c2294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8cf1f3c40323cf00f100c033cccf30f1
noncomputable def c2294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c003c00cc030f3b3ce00380cec338fce
noncomputable def c2294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2294tl c2294tr
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2294t⟩
theorem c2294tl_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tl.values = true := by
  decide +kernel
theorem c2294tr_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tr.values = true := by
  decide +kernel
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2294tl c2294tr (by decide +kernel) c2294tl_closed c2294tr_closed
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 8459847457
noncomputable def c2295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f233c7cf100cbc3103c733c00c033c3cf30f1
noncomputable def c2295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f3ce3f38c33c338cce003b00e03383ce
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2295t⟩
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tl.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tr.values = true := by
  decide +kernel
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 7903047457
noncomputable def c2296t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf303cccf0f383f203383033fc40f133c433c00c003c30c40f2
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2296t⟩
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  decide +kernel
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 8543047457
noncomputable def c2297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4cf233c7cf13fc7c31fcc433c00c0c3c3cf00f1
noncomputable def c2297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33c333f03c3ce3fc8cce3f3830f
noncomputable def c2297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2297tl c2297tr
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2297t⟩
theorem c2297tl_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297tl.values = true := by
  decide +kernel
theorem c2297tr_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297tr.values = true := by
  decide +kernel
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2297tl c2297tr (by decide +kernel) c2297tl_closed c2297tr_closed
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 8607047457
noncomputable def c2298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc43f233c7cf13fc7c31fcc433c00c0c3c3cf00f1
noncomputable def c2298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33cff3f03c3330f38fce33cc30f
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2298t⟩
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tl.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tr.values = true := by
  decide +kernel
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 7717519457
noncomputable def c2299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f0c31f0c7c3c00c003c30f033c
noncomputable def c2299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff8c0ff03ccfef0343f203fbcfe
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2299t⟩
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tl.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299tr.values = true := by
  decide +kernel
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 7717599457
noncomputable def c2300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff0f43f20ff80f100c033c33f0cf1
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2300t⟩
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  decide +kernel
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 7720679457
noncomputable def c2301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03cccf0fc83fe003ccf1033433c00c0c3003c4ccd
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2301t⟩
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  decide +kernel
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 7787847457
noncomputable def c2302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333fffef00c3fe33fbcfe3ff83f2f3c7c3203c4030c0c033c33c7c3e
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2302t⟩
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  decide +kernel
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 7851847457
noncomputable def c2303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32f0c40f133c433c00c0c3cf0f3031
noncomputable def c2303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ffbc03f03ccfef3c83f2f0fbcfe
noncomputable def c2303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2303tl c2303tr
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2303t⟩
theorem c2303tl_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303tl.values = true := by
  decide +kernel
theorem c2303tr_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303tr.values = true := by
  decide +kernel
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2303tl c2303tr (by decide +kernel) c2303tl_closed c2303tr_closed
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 7979847457
noncomputable def c2304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcbc3233c7cf10fcbf3c03c733c00c033c3cf30f1
noncomputable def c2304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf000f003f00f3fe3ffbcfef0f8cfe0ffbffe
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2304t⟩
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tl.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304tr.values = true := by
  decide +kernel
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 8299847457
noncomputable def c2305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbc3103c4cf1f0f033c00c003c30f0c31
noncomputable def c2305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333fc03303fc0f33fbcfe30fbc3e03f83fe
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2305t⟩
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tl.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tr.values = true := by
  decide +kernel
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 8491847457
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33333fcfef0f8cfe0ff8cf1f0cbc3100c033c03c43f2
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 8939847457
noncomputable def c2307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f233c7cf1f0cbf3c00c033c3cf00f1
noncomputable def c2307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333cffe33fbcfe0ffbffe
noncomputable def c2307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2307tl c2307tr
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2307t⟩
theorem c2307tl_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tl.values = true := by
  decide +kernel
theorem c2307tr_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307tr.values = true := by
  decide +kernel
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 1) c2307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2307tl c2307tr (by decide +kernel) c2307tl_closed c2307tr_closed
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 7765447477
noncomputable def c2308tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf0033c0ccf0f03c000c3c0300c0f3f03c
noncomputable def c2308tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c8f0f1fc3c7ff3c03cf03f3c3fcf000f1
noncomputable def c2308tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c2308tll c2308tlr
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33c30cf3c33cf00ffcf3bf003fc03c33ce3cfcbf3f200fc830f23c3cbf0f20cfc8f3ce
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2308t⟩
theorem c2308tll_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tll.values = true := by
  decide +kernel
theorem c2308tlr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tlr.values = true := by
  decide +kernel
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c2308tll c2308tlr (by decide +kernel) c2308tll_closed c2308tlr_closed
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 7797447477
noncomputable def c2309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cbcf10fc40f13ff3ffc33c7f3c0cf0f3c30f0030c0c03f0f0f03fc
noncomputable def c2309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fffef00cccf0ff8cfef3f8ff2f3c83f2ffc8ffe
noncomputable def c2309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2309tl c2309tr
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2309t⟩
theorem c2309tl_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tl.values = true := by
  decide +kernel
theorem c2309tr_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tr.values = true := by
  decide +kernel
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2309tl c2309tr (by decide +kernel) c2309tl_closed c2309tr_closed
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 7807047477
noncomputable def c2310tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4e79ab9b31ad9e6ae6cc9b679ab9b30009e6ae6cc6cdb9ab9b32736e6ae6cc03679ab9b326d6e6ae6cc035b9ab9b31ad6e6ae6cc00019ab9b3000000001809ed00000600000007099c001b9ab9b30136e6ae6cc
noncomputable def c2310tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xca05b368f369ec9cda3cda7b26d68f369ec035a3cda7b1ad68f369ec04da3cda7b26d980709ec036601c27b1ad980709ec6ce6002a7b2739e6ae6cc0026002a7b0139800a9ec9ce6002a7b00068f369ec
noncomputable def c2310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870968579788) c2310tll c2310tlr
noncomputable def c2310trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4e601e6bb9ad98079dda9b6601e7769b398003dc29cda3cd76e80098003dc2036601e77681368f35dba6b5a3cd76ea6d68f35dba001a3cd76e8000006538204e600036aa7398000daa035a3cd76e9b368f35dba
noncomputable def c2310trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x6cf6000e19dadd8079b579b7601e6d5e7398f3574f04e63cd5d3db398f3574f037601e6d5dad98f3574f00263cd5d3c0d98f3574f9cf6000143e7398079aee9cf6000100c13d800050f000e000e05e6d98f3574f
noncomputable def c2310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1870861409006) c2310trl c2310trr
noncomputable def c2310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2696568388769) c2310tl c2310tr
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf23cd40018000), (unpackWindows 16 3 5 0x9cf739cdb3982739b66d6cc0d980139cdad9b4136cdad6b5a06b40068000), c2310t⟩
theorem c2310tll_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310tll.values = true := by
  decide +kernel
theorem c2310tlr_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310tlr.values = true := by
  decide +kernel
theorem c2310tl_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870968579788) c2310tll c2310tlr (by decide +kernel) c2310tll_closed c2310tlr_closed
theorem c2310trl_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310trl.values = true := by
  decide +kernel
theorem c2310trr_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310trr.values = true := by
  decide +kernel
theorem c2310tr_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1870861409006) c2310trl c2310trr (by decide +kernel) c2310trl_closed c2310trr_closed
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2696568388769) c2310tl c2310tr (by decide +kernel) c2310tl_closed c2310tr_closed
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 7810247477
noncomputable def c2311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0f333c3f233cbcf2f00f03103c7c3c00c0c3c0cf3c32
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2311t⟩
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 1) c2311t.values = true := by
  decide +kernel
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 7874247477
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3032f0cbf3c03c70f10cf333c00c0c3cf0f0f3c
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc03f03cccf3fcbff2f3c83f2cfc8c03
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 1) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 7938247477
noncomputable def c2313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233cbf3c03c70f10cf333c00c0c3cf0f0f3c
noncomputable def c2313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc03f03cccfffc80030fcb3f23fcb003
noncomputable def c2313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2313tl c2313tr
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2313t⟩
theorem c2313tl_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313tl.values = true := by
  decide +kernel
theorem c2313tr_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313tr.values = true := by
  decide +kernel
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 1) c2313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2313tl c2313tr (by decide +kernel) c2313tl_closed c2313tr_closed
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 8130295477
noncomputable def c2314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccff00fc0f33c8c32f0c83f2303433c03c4c3c00c003cf0f3c0d
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2314t⟩
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 1) c2314t.values = true := by
  decide +kernel
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
noncomputable def c2315M : Machine 4 := unpackMachine4 8130303477
noncomputable def c2315tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d00c40f10037c3c00c003c30f033c
noncomputable def c2315tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccff00cc0ff03ccf230cbc3203c83f2
noncomputable def c2315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2315tl c2315tr
noncomputable def c2315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2315t⟩
theorem c2315tl_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tl.values = true := by
  decide +kernel
theorem c2315tr_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315tr.values = true := by
  decide +kernel
theorem c2315t_closed : every (GhostNGram.checkLocal c2315M c2315S 1) c2315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2315tl c2315tr (by decide +kernel) c2315tl_closed c2315tr_closed
noncomputable def c2315 : VerifiedNonhalting4 := ⟨c2315M,
  GhostNGram.check_neverHalts c2315M c2315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2315t_closed)⟩
noncomputable def c2316M : Machine 4 := unpackMachine4 8130319477
noncomputable def c2316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0340f13037c3c00c003c30f033c
noncomputable def c2316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0ff03fc03f0c8cf20fc800f
noncomputable def c2316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2316tl c2316tr
noncomputable def c2316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2316t⟩
theorem c2316tl_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tl.values = true := by
  decide +kernel
theorem c2316tr_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316tr.values = true := by
  decide +kernel
theorem c2316t_closed : every (GhostNGram.checkLocal c2316M c2316S 1) c2316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2316tl c2316tr (by decide +kernel) c2316tl_closed c2316tr_closed
noncomputable def c2316 : VerifiedNonhalting4 := ⟨c2316M,
  GhostNGram.check_neverHalts c2316M c2316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2316t_closed)⟩
noncomputable def c2317M : Machine 4 := unpackMachine4 8130335477
noncomputable def c2317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333fc03f03ccf2f3f7c320fcbc3d03c4c3df0f0030f0c0c3c0cf0cfd
noncomputable def c2317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2317t⟩
theorem c2317t_closed : every (GhostNGram.checkLocal c2317M c2317S 1) c2317t.values = true := by
  decide +kernel
noncomputable def c2317 : VerifiedNonhalting4 := ⟨c2317M,
  GhostNGram.check_neverHalts c2317M c2317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2317t_closed)⟩
noncomputable def c2318M : Machine 4 := unpackMachine4 8130383477
noncomputable def c2318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd03f4c3df0f4cfd03c4f3cfcf3c3c00c0c3c0cf03f1
noncomputable def c2318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff00fc0ff33c3f23fc8cf2fff7c32f3cbff2
noncomputable def c2318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2318tl c2318tr
noncomputable def c2318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2318t⟩
theorem c2318tl_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tl.values = true := by
  decide +kernel
theorem c2318tr_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318tr.values = true := by
  decide +kernel
theorem c2318t_closed : every (GhostNGram.checkLocal c2318M c2318S 1) c2318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2318tl c2318tr (by decide +kernel) c2318tl_closed c2318tr_closed
noncomputable def c2318 : VerifiedNonhalting4 := ⟨c2318M,
  GhostNGram.check_neverHalts c2318M c2318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2318t_closed)⟩
noncomputable def c2319M : Machine 4 := unpackMachine4 8130399477
noncomputable def c2319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3d03c4c3df0f433c3cf0c3c00c0330f0f3f3c
noncomputable def c2319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff03ff0f033fc03fc0fcf2fcc8cf20fcbcc3
noncomputable def c2319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2319tl c2319tr
noncomputable def c2319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2319t⟩
theorem c2319tl_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tl.values = true := by
  decide +kernel
theorem c2319tr_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319tr.values = true := by
  decide +kernel
theorem c2319t_closed : every (GhostNGram.checkLocal c2319M c2319S 1) c2319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2319tl c2319tr (by decide +kernel) c2319tl_closed c2319tr_closed
noncomputable def c2319 : VerifiedNonhalting4 := ⟨c2319M,
  GhostNGram.check_neverHalts c2319M c2319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2319t_closed)⟩
noncomputable def c2320M : Machine 4 := unpackMachine4 8213447477
noncomputable def c2320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccff00fc0f3038cf20fcbc0e30c833c03c4c3c00c003cf0f3c32
noncomputable def c2320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2320t⟩
theorem c2320t_closed : every (GhostNGram.checkLocal c2320M c2320S 1) c2320t.values = true := by
  decide +kernel
noncomputable def c2320 : VerifiedNonhalting4 := ⟨c2320M,
  GhostNGram.check_neverHalts c2320M c2320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2320t_closed)⟩
noncomputable def c2321M : Machine 4 := unpackMachine4 8223047477
noncomputable def c2321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c80f130cbc3c00c003c30f033c
noncomputable def c2321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0ff03fc030fc8c0ef03800f
noncomputable def c2321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2321tl c2321tr
noncomputable def c2321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2321t⟩
theorem c2321tl_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tl.values = true := by
  decide +kernel
theorem c2321tr_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321tr.values = true := by
  decide +kernel
theorem c2321t_closed : every (GhostNGram.checkLocal c2321M c2321S 1) c2321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2321tl c2321tr (by decide +kernel) c2321tl_closed c2321tr_closed
noncomputable def c2321 : VerifiedNonhalting4 := ⟨c2321M,
  GhostNGram.check_neverHalts c2321M c2321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2321t_closed)⟩
noncomputable def c2322M : Machine 4 := unpackMachine4 8245447477
noncomputable def c2322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333fc03f03cc3e33c83f2f0f80f133f3cfc0cf003030f3c3c03f3c32
noncomputable def c2322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2322t⟩
theorem c2322t_closed : every (GhostNGram.checkLocal c2322M c2322S 1) c2322t.values = true := by
  decide +kernel
noncomputable def c2322 : VerifiedNonhalting4 := ⟨c2322M,
  GhostNGram.check_neverHalts c2322M c2322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2322t_closed)⟩
noncomputable def c2323M : Machine 4 := unpackMachine4 8255047477
noncomputable def c2323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf203c7c32fcc833c3cf0c3c00c0330f0f3f3c
noncomputable def c2323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff03ff0f033fc03fc0cf3e30fbc3efcfbcc3
noncomputable def c2323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2323tl c2323tr
noncomputable def c2323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2323t⟩
theorem c2323tl_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tl.values = true := by
  decide +kernel
theorem c2323tr_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323tr.values = true := by
  decide +kernel
theorem c2323t_closed : every (GhostNGram.checkLocal c2323M c2323S 1) c2323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2323tl c2323tr (by decide +kernel) c2323tl_closed c2323tr_closed
noncomputable def c2323 : VerifiedNonhalting4 := ⟨c2323M,
  GhostNGram.check_neverHalts c2323M c2323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2323t_closed)⟩
noncomputable def c2324M : Machine 4 := unpackMachine4 8258247477
noncomputable def c2324t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03cccff00ccf20fc8c0f30c833c03c4c3c00c003cf0f3c32
noncomputable def c2324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2324t⟩
theorem c2324t_closed : every (GhostNGram.checkLocal c2324M c2324S 1) c2324t.values = true := by
  decide +kernel
noncomputable def c2324 : VerifiedNonhalting4 := ⟨c2324M,
  GhostNGram.check_neverHalts c2324M c2324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2324t_closed)⟩
noncomputable def c2325M : Machine 4 := unpackMachine4 8386255477
noncomputable def c2325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4ccd3cf3f3c03c7c3c0cf303c00c3c3030f333c
noncomputable def c2325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfffcbc33f03c3f2cfc8cf230cbc32f3c8ff2
noncomputable def c2325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2325tl c2325tr
noncomputable def c2325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2325t⟩
theorem c2325tl_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tl.values = true := by
  decide +kernel
theorem c2325tr_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325tr.values = true := by
  decide +kernel
theorem c2325t_closed : every (GhostNGram.checkLocal c2325M c2325S 1) c2325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2325tl c2325tr (by decide +kernel) c2325tl_closed c2325tr_closed
noncomputable def c2325 : VerifiedNonhalting4 := ⟨c2325M,
  GhostNGram.check_neverHalts c2325M c2325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2325t_closed)⟩
noncomputable def c2326M : Machine 4 := unpackMachine4 8386263477
noncomputable def c2326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdc3c700d00c4f3cfcf00f10cf0c3cf0f003c00c3c30c0f333c
noncomputable def c2326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccff0ccff2ffc8c0f0fc8cf2f3c80f230cbc32c3cb3f2
noncomputable def c2326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2326tl c2326tr
noncomputable def c2326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2326t⟩
theorem c2326tl_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tl.values = true := by
  decide +kernel
theorem c2326tr_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326tr.values = true := by
  decide +kernel
theorem c2326t_closed : every (GhostNGram.checkLocal c2326M c2326S 1) c2326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2326tl c2326tr (by decide +kernel) c2326tl_closed c2326tr_closed
noncomputable def c2326 : VerifiedNonhalting4 := ⟨c2326M,
  GhostNGram.check_neverHalts c2326M c2326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2326t_closed)⟩
noncomputable def c2327M : Machine 4 := unpackMachine4 8386279477
noncomputable def c2327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0cf00f10334c3c00c0c30f0c3c3c
noncomputable def c2327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f00ff03fc33f0c8cf20fc800f
noncomputable def c2327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2327tl c2327tr
noncomputable def c2327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2327t⟩
theorem c2327tl_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tl.values = true := by
  decide +kernel
theorem c2327tr_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327tr.values = true := by
  decide +kernel
theorem c2327t_closed : every (GhostNGram.checkLocal c2327M c2327S 1) c2327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2327tl c2327tr (by decide +kernel) c2327tl_closed c2327tr_closed
noncomputable def c2327 : VerifiedNonhalting4 := ⟨c2327M,
  GhostNGram.check_neverHalts c2327M c2327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2327t_closed)⟩
noncomputable def c2328M : Machine 4 := unpackMachine4 8386295477
noncomputable def c2328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f3cfcf3c3c00c3c3030f033c
noncomputable def c2328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc33f03fcf2f337c3233c83f2
noncomputable def c2328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2328tl c2328tr
noncomputable def c2328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2328t⟩
theorem c2328tl_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tl.values = true := by
  decide +kernel
theorem c2328tr_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328tr.values = true := by
  decide +kernel
theorem c2328t_closed : every (GhostNGram.checkLocal c2328M c2328S 1) c2328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2328tl c2328tr (by decide +kernel) c2328tl_closed c2328tr_closed
noncomputable def c2328 : VerifiedNonhalting4 := ⟨c2328M,
  GhostNGram.check_neverHalts c2328M c2328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2328t_closed)⟩
noncomputable def c2329M : Machine 4 := unpackMachine4 8386303477
noncomputable def c2329tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a002abb00000003281aee601e2362bb9da388d8aee788e2360000598ea9caee63c5a2c0000006ea9c00000000602bb480001800000c63aa72bb9c7168b0
noncomputable def c2329tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x62cc65500003c59956b5d8f11c4d05771c47136b5dc711c4d05778b47136b5de2d1c4d00018b30a0415d8003c25ad76000f09415d8f11c4d
noncomputable def c2329tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93897345) c2329tll c2329tlr
noncomputable def c2329trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x318538200016614e0800ae238b6d056b88e2db40000065382056a01e2db400ada38b6d00011c5995400ac716655002a01e2db415ada38b6d
noncomputable def c2329trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15d8f169b305771c5a6cc003d98c717000f8b31c5c15de2cc9b3ad76000120c15d800050f002a000f6e800ad98cdba002b8b336e80038003717
noncomputable def c2329tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 93012889002) c2329trl c2329trr
noncomputable def c2329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2834392661) c2329tl c2329tr
noncomputable def c2329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc47168e003c47161e2d1c44788e2d1c59966300018000), (unpackWindows 5 3 5 0x56bb05760ad400a8000), c2329t⟩
theorem c2329tll_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329tll.values = true := by
  decide +kernel
theorem c2329tlr_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329tlr.values = true := by
  decide +kernel
theorem c2329tl_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93897345) c2329tll c2329tlr (by decide +kernel) c2329tll_closed c2329tlr_closed
theorem c2329trl_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329trl.values = true := by
  decide +kernel
theorem c2329trr_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329trr.values = true := by
  decide +kernel
theorem c2329tr_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 93012889002) c2329trl c2329trr (by decide +kernel) c2329trl_closed c2329trr_closed
theorem c2329t_closed : every (GhostNGram.checkLocal c2329M c2329S 2) c2329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2834392661) c2329tl c2329tr (by decide +kernel) c2329tl_closed c2329tr_closed
noncomputable def c2329 : VerifiedNonhalting4 := ⟨c2329M,
  GhostNGram.check_neverHalts c2329M c2329S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2329t_closed)⟩
noncomputable def c2330M : Machine 4 := unpackMachine4 8386319477
noncomputable def c2330tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0cd3c0c800f1ff0f0033c3c3340c3c0f0f0303c000c3f030fc0f0fc3c
noncomputable def c2330tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f30f0c33c330ffc3ccf00f3cc3c03f2fc0cff3320ccc8f3320c3c8f0f3
noncomputable def c2330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2330tl c2330tr
noncomputable def c2330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2330t⟩
theorem c2330tl_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330tl.values = true := by
  decide +kernel
theorem c2330tr_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330tr.values = true := by
  decide +kernel
theorem c2330t_closed : every (GhostNGram.checkLocal c2330M c2330S 2) c2330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2330tl c2330tr (by decide +kernel) c2330tl_closed c2330tr_closed
noncomputable def c2330 : VerifiedNonhalting4 := ⟨c2330M,
  GhostNGram.check_neverHalts c2330M c2330S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2330t_closed)⟩
noncomputable def c2331M : Machine 4 := unpackMachine4 8386335477
noncomputable def c2331t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03cccf0fcbc3233cbc3333f433c03c4c3c00c3c30f0f3cfd
noncomputable def c2331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2331t⟩
theorem c2331t_closed : every (GhostNGram.checkLocal c2331M c2331S 1) c2331t.values = true := by
  decide +kernel
noncomputable def c2331 : VerifiedNonhalting4 := ⟨c2331M,
  GhostNGram.check_neverHalts c2331M c2331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2331t_closed)⟩
noncomputable def c2332M : Machine 4 := unpackMachine4 8386359477
noncomputable def c2332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03cccf0fcbc3233cbc3333f433c03c4c3c00c3c30f0f3cfd
noncomputable def c2332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2332t⟩
theorem c2332t_closed : every (GhostNGram.checkLocal c2332M c2332S 1) c2332t.values = true := by
  decide +kernel
noncomputable def c2332 : VerifiedNonhalting4 := ⟨c2332M,
  GhostNGram.check_neverHalts c2332M c2332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2332t_closed)⟩
noncomputable def c2333M : Machine 4 := unpackMachine4 8386383477
noncomputable def c2333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfd03c43f1f3f433c3cf0c3c00c3c30f0f3f3c
noncomputable def c2333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03cccff33cff2ffcbcf2f0c8cf20fcbc33
noncomputable def c2333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2333tl c2333tr
noncomputable def c2333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2333t⟩
theorem c2333tl_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tl.values = true := by
  decide +kernel
theorem c2333tr_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333tr.values = true := by
  decide +kernel
theorem c2333t_closed : every (GhostNGram.checkLocal c2333M c2333S 1) c2333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2333tl c2333tr (by decide +kernel) c2333tl_closed c2333tr_closed
noncomputable def c2333 : VerifiedNonhalting4 := ⟨c2333M,
  GhostNGram.check_neverHalts c2333M c2333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2333t_closed)⟩
noncomputable def c2334M : Machine 4 := unpackMachine4 8386399477
noncomputable def c2334tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccf0033c0ccf0f03c000c3f0300c0f3f03c
noncomputable def c2334tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c8f0fdfc3f7ff3c03cf03f3c3fcf000f1
noncomputable def c2334tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c2334tll c2334tlr
noncomputable def c2334tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3c33cf3cf3cf0cffc03c30cffc33ff0333cfcbf3f200fc830f23c3cbf0f20cfc8f00f
noncomputable def c2334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2334tl c2334tr
noncomputable def c2334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2334t⟩
theorem c2334tll_closed : every (GhostNGram.checkLocal c2334M c2334S 2) c2334tll.values = true := by
  decide +kernel
theorem c2334tlr_closed : every (GhostNGram.checkLocal c2334M c2334S 2) c2334tlr.values = true := by
  decide +kernel
theorem c2334tl_closed : every (GhostNGram.checkLocal c2334M c2334S 2) c2334tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c2334tll c2334tlr (by decide +kernel) c2334tll_closed c2334tlr_closed
theorem c2334tr_closed : every (GhostNGram.checkLocal c2334M c2334S 2) c2334tr.values = true := by
  decide +kernel
theorem c2334t_closed : every (GhostNGram.checkLocal c2334M c2334S 2) c2334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2334tl c2334tr (by decide +kernel) c2334tl_closed c2334tr_closed
noncomputable def c2334 : VerifiedNonhalting4 := ⟨c2334M,
  GhostNGram.check_neverHalts c2334M c2334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2334t_closed)⟩
noncomputable def c2335M : Machine 4 := unpackMachine4 8453447477
noncomputable def c2335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4c32fcf3c3103c433cccf0c3c00c303cf0f0f3c
noncomputable def c2335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff33bc33f03cff2ffc83f233cbcf2cfc8cce
noncomputable def c2335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2335tl c2335tr
noncomputable def c2335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2335t⟩
theorem c2335tl_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tl.values = true := by
  decide +kernel
theorem c2335tr_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335tr.values = true := by
  decide +kernel
theorem c2335t_closed : every (GhostNGram.checkLocal c2335M c2335S 1) c2335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2335tl c2335tr (by decide +kernel) c2335tl_closed c2335tr_closed
noncomputable def c2335 : VerifiedNonhalting4 := ⟨c2335M,
  GhostNGram.check_neverHalts c2335M c2335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2335t_closed)⟩
noncomputable def c2336M : Machine 4 := unpackMachine4 8459847477
noncomputable def c2336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3233cb0f1f0c40f100cb33c3cf3c3c00c0c3c0cf3f3c
noncomputable def c2336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf30cfc33f03f00e3338ff20fcb3f2ffcbcce
noncomputable def c2336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2336tl c2336tr
noncomputable def c2336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2336t⟩
theorem c2336tl_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tl.values = true := by
  decide +kernel
theorem c2336tr_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336tr.values = true := by
  decide +kernel
theorem c2336t_closed : every (GhostNGram.checkLocal c2336M c2336S 1) c2336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2336tl c2336tr (by decide +kernel) c2336tl_closed c2336tr_closed
noncomputable def c2336 : VerifiedNonhalting4 := ⟨c2336M,
  GhostNGram.check_neverHalts c2336M c2336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2336t_closed)⟩
noncomputable def c2337M : Machine 4 := unpackMachine4 8469447477
noncomputable def c2337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7f3cf0c433c00c0c3cf0f0f3c
noncomputable def c2337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc33f03ccce33cbcf20fcbcce
noncomputable def c2337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2337tl c2337tr
noncomputable def c2337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2337t⟩
theorem c2337tl_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tl.values = true := by
  decide +kernel
theorem c2337tr_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337tr.values = true := by
  decide +kernel
theorem c2337t_closed : every (GhostNGram.checkLocal c2337M c2337S 1) c2337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2337tl c2337tr (by decide +kernel) c2337tl_closed c2337tr_closed
noncomputable def c2337 : VerifiedNonhalting4 := ⟨c2337M,
  GhostNGram.check_neverHalts c2337M c2337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2337t_closed)⟩
noncomputable def c2338M : Machine 4 := unpackMachine4 8475847477
noncomputable def c2338tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12ae247800056b891e00012630e0807bd6b5ae100000194e08000571238201ef8956b84000000328101ee5c4aac4008800a8ec00000000600000006e89c8ed20000a0407bcab5ae1
noncomputable def c2338tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf2ae2f2c003d6b8bcb000e000dc5e31d80004830476000143c003e24cbb3000f5ad7178003e255c5e000f2ad7178000624c646046200036a80088003dba00225c4991811880b896e
noncomputable def c2338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2413100555302) c2338tl c2338tr
noncomputable def c2338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x15ae255c00b8ad6b2ad712a9712c49800140018000), (unpackWindows 5 3 5 0x463b046200440038000), c2338t⟩
theorem c2338tl_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338tl.values = true := by
  decide +kernel
theorem c2338tr_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338tr.values = true := by
  decide +kernel
theorem c2338t_closed : every (GhostNGram.checkLocal c2338M c2338S 2) c2338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2413100555302) c2338tl c2338tr (by decide +kernel) c2338tl_closed c2338tr_closed
noncomputable def c2338 : VerifiedNonhalting4 := ⟨c2338M,
  GhostNGram.check_neverHalts c2338M c2338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2338t_closed)⟩
noncomputable def c2339M : Machine 4 := unpackMachine4 8485447477
noncomputable def c2339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03cccff3f83f233fbc33f0cbc3103c7c3c00c0c3c0cf0cf2
noncomputable def c2339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2339t⟩
theorem c2339t_closed : every (GhostNGram.checkLocal c2339M c2339S 1) c2339t.values = true := by
  decide +kernel
noncomputable def c2339 : VerifiedNonhalting4 := ⟨c2339M,
  GhostNGram.check_neverHalts c2339M c2339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2339t_closed)⟩
noncomputable def c2340M : Machine 4 := unpackMachine4 8491847477
noncomputable def c2340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccff0cfc0f33f83f2f0fbcfef0cbc3103c7c3c00c0c3c0cf0cf2
noncomputable def c2340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2340t⟩
theorem c2340t_closed : every (GhostNGram.checkLocal c2340M c2340S 1) c2340t.values = true := by
  decide +kernel
noncomputable def c2340 : VerifiedNonhalting4 := ⟨c2340M,
  GhostNGram.check_neverHalts c2340M c2340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2340t_closed)⟩
noncomputable def c2341M : Machine 4 := unpackMachine4 8495047477
noncomputable def c2341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03cccff3f83f233fbc33f0cbc3103c7c3c00c0c3c0cf0cf2
noncomputable def c2341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2341t⟩
theorem c2341t_closed : every (GhostNGram.checkLocal c2341M c2341S 1) c2341t.values = true := by
  decide +kernel
noncomputable def c2341 : VerifiedNonhalting4 := ⟨c2341M,
  GhostNGram.check_neverHalts c2341M c2341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2341t_closed)⟩
noncomputable def c2342M : Machine 4 := unpackMachine4 8501447477
noncomputable def c2342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4ffcfff033c00c0c3cf0f03fc
noncomputable def c2342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc33f03ccfef0c8cf20fcbcfe
noncomputable def c2342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2342tl c2342tr
noncomputable def c2342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2342t⟩
theorem c2342tl_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tl.values = true := by
  decide +kernel
theorem c2342tr_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342tr.values = true := by
  decide +kernel
theorem c2342t_closed : every (GhostNGram.checkLocal c2342M c2342S 1) c2342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2342tl c2342tr (by decide +kernel) c2342tl_closed c2342tr_closed
noncomputable def c2342 : VerifiedNonhalting4 := ⟨c2342M,
  GhostNGram.check_neverHalts c2342M c2342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2342t_closed)⟩
noncomputable def c2343M : Machine 4 := unpackMachine4 8507847477
noncomputable def c2343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f203c7c3233c8f3cfcf3c3c00c0c3c0cf3c31
noncomputable def c2343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03cccff33cffefffbcfeffc8cfe0ffbc33
noncomputable def c2343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2343tl c2343tr
noncomputable def c2343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2343t⟩
theorem c2343tl_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tl.values = true := by
  decide +kernel
theorem c2343tr_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343tr.values = true := by
  decide +kernel
theorem c2343t_closed : every (GhostNGram.checkLocal c2343M c2343S 1) c2343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2343tl c2343tr (by decide +kernel) c2343tl_closed c2343tr_closed
noncomputable def c2343 : VerifiedNonhalting4 := ⟨c2343M,
  GhostNGram.check_neverHalts c2343M c2343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2343t_closed)⟩
noncomputable def c2344M : Machine 4 := unpackMachine4 8511047477
noncomputable def c2344tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccf0333c3ccf3f03c000c0303c3c0f0033c
noncomputable def c2344tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c8f032fc0cbf0310fcf0ff3cffcf000f1
noncomputable def c2344tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c2344tll c2344tlr
noncomputable def c2344tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3c33cf3cf3cf0cffc03c30cffc33ff0333c3fbf0fe3cfcbf0f200fc833f2fcfc8f00f
noncomputable def c2344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2344tl c2344tr
noncomputable def c2344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2344t⟩
theorem c2344tll_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tll.values = true := by
  decide +kernel
theorem c2344tlr_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tlr.values = true := by
  decide +kernel
theorem c2344tl_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c2344tll c2344tlr (by decide +kernel) c2344tll_closed c2344tlr_closed
theorem c2344tr_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344tr.values = true := by
  decide +kernel
theorem c2344t_closed : every (GhostNGram.checkLocal c2344M c2344S 2) c2344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2344tl c2344tr (by decide +kernel) c2344tl_closed c2344tr_closed
noncomputable def c2344 : VerifiedNonhalting4 := ⟨c2344M,
  GhostNGram.check_neverHalts c2344M c2344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2344t_closed)⟩
noncomputable def c2345M : Machine 4 := unpackMachine4 8514247477
noncomputable def c2345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0f333ccf20fcbc330cf00f100c0c3cf0f3c32
noncomputable def c2345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2345t⟩
theorem c2345t_closed : every (GhostNGram.checkLocal c2345M c2345S 1) c2345t.values = true := by
  decide +kernel
noncomputable def c2345 : VerifiedNonhalting4 := ⟨c2345M,
  GhostNGram.check_neverHalts c2345M c2345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2345t_closed)⟩
noncomputable def c2346M : Machine 4 := unpackMachine4 8712647477
noncomputable def c2346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333fc33f03c3f233cbcf2f0380f1f3f30310cf003030f3c3c33f3c32
noncomputable def c2346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2346t⟩
theorem c2346t_closed : every (GhostNGram.checkLocal c2346M c2346S 1) c2346t.values = true := by
  decide +kernel
noncomputable def c2346 : VerifiedNonhalting4 := ⟨c2346M,
  GhostNGram.check_neverHalts c2346M c2346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2346t_closed)⟩
noncomputable def c2347M : Machine 4 := unpackMachine4 8735047477
noncomputable def c2347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4cfcf3f3c3c00c003c30f033c
noncomputable def c2347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0ff03fc0ef0c8cf20fcbc33
noncomputable def c2347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2347tl c2347tr
noncomputable def c2347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2347t⟩
theorem c2347tl_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tl.values = true := by
  decide +kernel
theorem c2347tr_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347tr.values = true := by
  decide +kernel
theorem c2347t_closed : every (GhostNGram.checkLocal c2347M c2347S 1) c2347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2347tl c2347tr (by decide +kernel) c2347tl_closed c2347tr_closed
noncomputable def c2347 : VerifiedNonhalting4 := ⟨c2347M,
  GhostNGram.check_neverHalts c2347M c2347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2347t_closed)⟩
noncomputable def c2348M : Machine 4 := unpackMachine4 8767047477
noncomputable def c2348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fcf0cfcf3f033c00c0c3cf0f0f3c
noncomputable def c2348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fc3e33cbcf20fcbc33
noncomputable def c2348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2348tl c2348tr
noncomputable def c2348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2348t⟩
theorem c2348tl_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tl.values = true := by
  decide +kernel
theorem c2348tr_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348tr.values = true := by
  decide +kernel
theorem c2348t_closed : every (GhostNGram.checkLocal c2348M c2348S 1) c2348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2348tl c2348tr (by decide +kernel) c2348tl_closed c2348tr_closed
noncomputable def c2348 : VerifiedNonhalting4 := ⟨c2348M,
  GhostNGram.check_neverHalts c2348M c2348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2348t_closed)⟩
noncomputable def c2349M : Machine 4 := unpackMachine4 8770255477
noncomputable def c2349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdfcf00f1c3c433cccf0c3c00c303cf0f0f3c
noncomputable def c2349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fff2f0cfc0f0fcb3f2f0c8cf2f3c8ff2
noncomputable def c2349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2349tl c2349tr
noncomputable def c2349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2349t⟩
theorem c2349tl_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tl.values = true := by
  decide +kernel
theorem c2349tr_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349tr.values = true := by
  decide +kernel
theorem c2349t_closed : every (GhostNGram.checkLocal c2349M c2349S 1) c2349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2349tl c2349tr (by decide +kernel) c2349tl_closed c2349tr_closed
noncomputable def c2349 : VerifiedNonhalting4 := ⟨c2349M,
  GhostNGram.check_neverHalts c2349M c2349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2349t_closed)⟩
noncomputable def c2350M : Machine 4 := unpackMachine4 8770279477
noncomputable def c2350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd0cf00f10334c3c00c0c30f0c3c3c
noncomputable def c2350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f00ff03fc33f0c8cf20fc800f
noncomputable def c2350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2350tl c2350tr
noncomputable def c2350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2350t⟩
theorem c2350tl_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tl.values = true := by
  decide +kernel
theorem c2350tr_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350tr.values = true := by
  decide +kernel
theorem c2350t_closed : every (GhostNGram.checkLocal c2350M c2350S 1) c2350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2350tl c2350tr (by decide +kernel) c2350tl_closed c2350tr_closed
noncomputable def c2350 : VerifiedNonhalting4 := ⟨c2350M,
  GhostNGram.check_neverHalts c2350M c2350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2350t_closed)⟩
noncomputable def c2351M : Machine 4 := unpackMachine4 8770295477
noncomputable def c2351t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333fc33f03fcf2f0c8cf20fc8ccdfcf00f10cf003030f3c3c3cf3ccd
noncomputable def c2351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2351t⟩
theorem c2351t_closed : every (GhostNGram.checkLocal c2351M c2351S 1) c2351t.values = true := by
  decide +kernel
noncomputable def c2351 : VerifiedNonhalting4 := ⟨c2351M,
  GhostNGram.check_neverHalts c2351M c2351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2351t_closed)⟩
noncomputable def c2352M : Machine 4 := unpackMachine4 8770303477
noncomputable def c2352tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x37f3c00c40f1f0f033c00c003c30f0f3c
noncomputable def c2352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f334fcdff37f0df03430d3c34ccd
noncomputable def c2352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2352tll c2352tlr
noncomputable def c2352trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccff2ffcbc3333cbcf23ccbf3203c83f2
noncomputable def c2352trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0fffccc0ff03ff0f
noncomputable def c2352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2352trl c2352trr
noncomputable def c2352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2352tl c2352tr
noncomputable def c2352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2352t⟩
theorem c2352tll_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tll.values = true := by
  decide +kernel
theorem c2352tlr_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tlr.values = true := by
  decide +kernel
theorem c2352tl_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2352tll c2352tlr (by decide +kernel) c2352tll_closed c2352tlr_closed
theorem c2352trl_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352trl.values = true := by
  decide +kernel
theorem c2352trr_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352trr.values = true := by
  decide +kernel
theorem c2352tr_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2352trl c2352trr (by decide +kernel) c2352trl_closed c2352trr_closed
theorem c2352t_closed : every (GhostNGram.checkLocal c2352M c2352S 1) c2352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2352tl c2352tr (by decide +kernel) c2352tl_closed c2352tr_closed
noncomputable def c2352 : VerifiedNonhalting4 := ⟨c2352M,
  GhostNGram.check_neverHalts c2352M c2352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2352t_closed)⟩
noncomputable def c2353M : Machine 4 := unpackMachine4 8770319477
noncomputable def c2353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccbc323ccbfcdf334fcd30c80f13cf3f3cf0f003000f0c3c0cf0ccd
noncomputable def c2353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0f0c3cf0f333fff3fccfcf3ffcbcf20fc8ff2f0cfc0f
noncomputable def c2353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2353tl c2353tr
noncomputable def c2353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2353t⟩
theorem c2353tl_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tl.values = true := by
  decide +kernel
theorem c2353tr_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353tr.values = true := by
  decide +kernel
theorem c2353t_closed : every (GhostNGram.checkLocal c2353M c2353S 1) c2353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2353tl c2353tr (by decide +kernel) c2353tl_closed c2353tr_closed
noncomputable def c2353 : VerifiedNonhalting4 := ⟨c2353M,
  GhostNGram.check_neverHalts c2353M c2353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2353t_closed)⟩
noncomputable def c2354M : Machine 4 := unpackMachine4 8770335477
noncomputable def c2354t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0f333c3f2f0c8cf2f0cc0f133f7c3c00c0c3c0cf3cfd
noncomputable def c2354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2354t⟩
theorem c2354t_closed : every (GhostNGram.checkLocal c2354M c2354S 1) c2354t.values = true := by
  decide +kernel
noncomputable def c2354 : VerifiedNonhalting4 := ⟨c2354M,
  GhostNGram.check_neverHalts c2354M c2354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2354t_closed)⟩
noncomputable def c2355M : Machine 4 := unpackMachine4 8770383477
noncomputable def c2355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd0fc4cfdf3f4f3cfcf3c3c00c0c3c0cf00f1
noncomputable def c2355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03cccff33cff2ffcbcf2f0c8cf20fcbc33
noncomputable def c2355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2355tl c2355tr
noncomputable def c2355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2355t⟩
theorem c2355tl_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tl.values = true := by
  decide +kernel
theorem c2355tr_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355tr.values = true := by
  decide +kernel
theorem c2355t_closed : every (GhostNGram.checkLocal c2355M c2355S 1) c2355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2355tl c2355tr (by decide +kernel) c2355tl_closed c2355tr_closed
noncomputable def c2355 : VerifiedNonhalting4 := ⟨c2355M,
  GhostNGram.check_neverHalts c2355M c2355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2355t_closed)⟩
noncomputable def c2356M : Machine 4 := unpackMachine4 8770399477
noncomputable def c2356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf2f0cbf323ff4cfdf3f7ffdfcf033c3cf0c3c00c0330f0f00f1
noncomputable def c2356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33ff0f333c3cfffcff33f3cfff20fc8ff2f0cfc0f
noncomputable def c2356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2356tl c2356tr
noncomputable def c2356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2356t⟩
theorem c2356tl_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tl.values = true := by
  decide +kernel
theorem c2356tr_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356tr.values = true := by
  decide +kernel
theorem c2356t_closed : every (GhostNGram.checkLocal c2356M c2356S 1) c2356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2356tl c2356tr (by decide +kernel) c2356tl_closed c2356tr_closed
noncomputable def c2356 : VerifiedNonhalting4 := ⟨c2356M,
  GhostNGram.check_neverHalts c2356M c2356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2356t_closed)⟩
noncomputable def c2357M : Machine 4 := unpackMachine4 8853447477
noncomputable def c2357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333fc33f03cccef3c83f2f33bc32fcf00f10cf003030f3c3c3cf0cf2
noncomputable def c2357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2357t⟩
theorem c2357t_closed : every (GhostNGram.checkLocal c2357M c2357S 1) c2357t.values = true := by
  decide +kernel
noncomputable def c2357 : VerifiedNonhalting4 := ⟨c2357M,
  GhostNGram.check_neverHalts c2357M c2357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2357t_closed)⟩
noncomputable def c2358M : Machine 4 := unpackMachine4 8863047477
noncomputable def c2358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcbcf20fcbf32f0c8f3233c80f13cf3f3cf0f003000f0c3c0cf0c32
noncomputable def c2358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0f0c3cf0f333fff3fccfcf3ff38ccef338fcef0cfc0f
noncomputable def c2358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2358tl c2358tr
noncomputable def c2358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2358t⟩
theorem c2358tl_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tl.values = true := by
  decide +kernel
theorem c2358tr_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358tr.values = true := by
  decide +kernel
theorem c2358t_closed : every (GhostNGram.checkLocal c2358M c2358S 1) c2358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2358tl c2358tr (by decide +kernel) c2358tl_closed c2358tr_closed
noncomputable def c2358 : VerifiedNonhalting4 := ⟨c2358M,
  GhostNGram.check_neverHalts c2358M c2358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2358t_closed)⟩
noncomputable def c2359M : Machine 4 := unpackMachine4 8869447477
noncomputable def c2359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0f333fcfe0fc8cfef0cc0f1f0cbc3c00c0c3c0cf0cf2
noncomputable def c2359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2359t⟩
theorem c2359t_closed : every (GhostNGram.checkLocal c2359M c2359S 1) c2359t.values = true := by
  decide +kernel
noncomputable def c2359 : VerifiedNonhalting4 := ⟨c2359M,
  GhostNGram.check_neverHalts c2359M c2359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2359t_closed)⟩
noncomputable def c2360M : Machine 4 := unpackMachine4 8885447477
noncomputable def c2360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333fc33f03ccfe33c83f2f3f80f13ff3ffc0cf003030f3c3c0ff3c32
noncomputable def c2360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2360t⟩
theorem c2360t_closed : every (GhostNGram.checkLocal c2360M c2360S 1) c2360t.values = true := by
  decide +kernel
noncomputable def c2360 : VerifiedNonhalting4 := ⟨c2360M,
  GhostNGram.check_neverHalts c2360M c2360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2360t_closed)⟩
noncomputable def c2361M : Machine 4 := unpackMachine4 8895047477
noncomputable def c2361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff20fc8ff233cbc32fccbcf2fcf033c3cf0c3c00c0330f0f00f1
noncomputable def c2361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33ff0f333c3cfffcff33f3cfffef3f8ffef0cfc0f
noncomputable def c2361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2361tl c2361tr
noncomputable def c2361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2361t⟩
theorem c2361tl_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tl.values = true := by
  decide +kernel
theorem c2361tr_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361tr.values = true := by
  decide +kernel
theorem c2361t_closed : every (GhostNGram.checkLocal c2361M c2361S 1) c2361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2361tl c2361tr (by decide +kernel) c2361tl_closed c2361tr_closed
noncomputable def c2361 : VerifiedNonhalting4 := ⟨c2361M,
  GhostNGram.check_neverHalts c2361M c2361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2361t_closed)⟩
noncomputable def c2362M : Machine 4 := unpackMachine4 8898247477
noncomputable def c2362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf0fc8cf2f3cbc3303c4f3cfcf3c3c00c0c3c0cf3c32
noncomputable def c2362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2362t⟩
theorem c2362t_closed : every (GhostNGram.checkLocal c2362M c2362S 1) c2362t.values = true := by
  decide +kernel
noncomputable def c2362 : VerifiedNonhalting4 := ⟨c2362M,
  GhostNGram.check_neverHalts c2362M c2362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2362t_closed)⟩
noncomputable def c2363M : Machine 4 := unpackMachine4 7759047497
noncomputable def c2363tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf1cf3c730f1003c430f1033c4c03c00cf00330000c0c03030cc0c33c
noncomputable def c2363tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ccf0f33c30cf0033f00cf0333f30c30f30f300300f38c3ce0c30f3cc3
noncomputable def c2363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2363tl c2363tr
noncomputable def c2363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2363t⟩
theorem c2363tl_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tl.values = true := by
  decide +kernel
theorem c2363tr_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363tr.values = true := by
  decide +kernel
theorem c2363t_closed : every (GhostNGram.checkLocal c2363M c2363S 2) c2363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2363tl c2363tr (by decide +kernel) c2363tl_closed c2363tr_closed
noncomputable def c2363 : VerifiedNonhalting4 := ⟨c2363M,
  GhostNGram.check_neverHalts c2363M c2363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2363t_closed)⟩
noncomputable def c2364M : Machine 4 := unpackMachine4 7768647497
noncomputable def c2364tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f0ccfc30cf0cc3c00cf0cf3c300f0c3f033fc0c0f0000c0c030333c00c3c
noncomputable def c2364tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc73ff10cfc430f1cc3c733f1cfcc40f310fcc4333133ff00331cccc400f1
noncomputable def c2364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c2364tll c2364tlr
noncomputable def c2364trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc30f30c30fc0c3303ccc0f3f0333f38c3ce03f38ccce00fc80cce00f3b3003
noncomputable def c2364trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf3f3fcf0f33c30cfcc33f3ccf0fc3c330fccc3f3fc3cf30f33c3cc03f3f0f
noncomputable def c2364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15555) c2364trl c2364trr
noncomputable def c2364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2364tl c2364tr
noncomputable def c2364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2364t⟩
theorem c2364tll_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tll.values = true := by
  decide +kernel
theorem c2364tlr_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tlr.values = true := by
  decide +kernel
theorem c2364tl_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c2364tll c2364tlr (by decide +kernel) c2364tll_closed c2364tlr_closed
theorem c2364trl_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364trl.values = true := by
  decide +kernel
theorem c2364trr_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364trr.values = true := by
  decide +kernel
theorem c2364tr_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15555) c2364trl c2364trr (by decide +kernel) c2364trl_closed c2364trr_closed
theorem c2364t_closed : every (GhostNGram.checkLocal c2364M c2364S 2) c2364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2364tl c2364tr (by decide +kernel) c2364tl_closed c2364tr_closed
noncomputable def c2364 : VerifiedNonhalting4 := ⟨c2364M,
  GhostNGram.check_neverHalts c2364M c2364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2364t_closed)⟩
noncomputable def c2365M : Machine 4 := unpackMachine4 7775047497
noncomputable def c2365tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf0c03c00cf0c33c30fc00ff0000c0c03000fc0cff0
noncomputable def c2365tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc80ff10ffc73ff1003c430f1303f0c3fc33ff330f1
noncomputable def c2365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53052) c2365tll c2365tlr
noncomputable def c2365trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc30c3f03cfc0c30c333f3b300300f38c3ce03f380f03
noncomputable def c2365trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3c33cfccf3c3fcfcc03c30cfccf0c3fc3cff0f30cf
noncomputable def c2365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13251) c2365trl c2365trr
noncomputable def c2365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2365tl c2365tr
noncomputable def c2365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2365t⟩
theorem c2365tll_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tll.values = true := by
  decide +kernel
theorem c2365tlr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tlr.values = true := by
  decide +kernel
theorem c2365tl_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53052) c2365tll c2365tlr (by decide +kernel) c2365tll_closed c2365tlr_closed
theorem c2365trl_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365trl.values = true := by
  decide +kernel
theorem c2365trr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365trr.values = true := by
  decide +kernel
theorem c2365tr_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13251) c2365trl c2365trr (by decide +kernel) c2365trl_closed c2365trr_closed
theorem c2365t_closed : every (GhostNGram.checkLocal c2365M c2365S 2) c2365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2365tl c2365tr (by decide +kernel) c2365tl_closed c2365tr_closed
noncomputable def c2365 : VerifiedNonhalting4 := ⟨c2365M,
  GhostNGram.check_neverHalts c2365M c2365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2365t_closed)⟩
noncomputable def c2366M : Machine 4 := unpackMachine4 7800647497
noncomputable def c2366tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fc03cf0cf3c303f0033c000c0c030300f0c33c
noncomputable def c2366tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcb3ff100fc80ff1003c430f1cc3c43ff1
noncomputable def c2366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c2366tll c2366tlr
noncomputable def c2366trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0f30c30cf0f300330ff80ffe33ff830c3
noncomputable def c2366trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3f33cf0ff3f30cfcff0f300f0c33c33cf
noncomputable def c2366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16323) c2366trl c2366trr
noncomputable def c2366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c2366tl c2366tr
noncomputable def c2366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c2366t⟩
theorem c2366tll_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366tll.values = true := by
  decide +kernel
theorem c2366tlr_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366tlr.values = true := by
  decide +kernel
theorem c2366tl_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c2366tll c2366tlr (by decide +kernel) c2366tll_closed c2366tlr_closed
theorem c2366trl_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366trl.values = true := by
  decide +kernel
theorem c2366trr_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366trr.values = true := by
  decide +kernel
theorem c2366tr_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16323) c2366trl c2366trr (by decide +kernel) c2366trl_closed c2366trr_closed
theorem c2366t_closed : every (GhostNGram.checkLocal c2366M c2366S 2) c2366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c2366tl c2366tr (by decide +kernel) c2366tl_closed c2366tr_closed
noncomputable def c2366 : VerifiedNonhalting4 := ⟨c2366M,
  GhostNGram.check_neverHalts c2366M c2366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2366t_closed)⟩
noncomputable def c2367M : Machine 4 := unpackMachine4 7807047497
noncomputable def c2367tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c4c3fc003c430f100cf0c33c000c0c030300f003fc
noncomputable def c2367tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33c3fc3cff0c30cf0c30f30c300ff8c3fecc00c0fc3
noncomputable def c2367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2367tl c2367tr
noncomputable def c2367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c2367t⟩
theorem c2367tl_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tl.values = true := by
  decide +kernel
theorem c2367tr_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367tr.values = true := by
  decide +kernel
theorem c2367t_closed : every (GhostNGram.checkLocal c2367M c2367S 2) c2367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2367tl c2367tr (by decide +kernel) c2367tl_closed c2367tr_closed
noncomputable def c2367 : VerifiedNonhalting4 := ⟨c2367M,
  GhostNGram.check_neverHalts c2367M c2367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2367t_closed)⟩
noncomputable def c2368M : Machine 4 := unpackMachine4 7810255497
noncomputable def c2368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fcc3333fff2cfc8ff2330f00d03c70f13cf00300cf333cfcf03f2
noncomputable def c2368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2368t⟩
theorem c2368t_closed : every (GhostNGram.checkLocal c2368M c2368S 1) c2368t.values = true := by
  decide +kernel
noncomputable def c2368 : VerifiedNonhalting4 := ⟨c2368M,
  GhostNGram.check_neverHalts c2368M c2368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2368t_closed)⟩
noncomputable def c2369M : Machine 4 := unpackMachine4 7810271497
noncomputable def c2369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc034032c0c40f1c3c733c3cf3c3c00c0c3c0cf3f3c
noncomputable def c2369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf330fcc3f03fff2300f3f2f3c83f23fcbc03
noncomputable def c2369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2369tl c2369tr
noncomputable def c2369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2369t⟩
theorem c2369tl_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tl.values = true := by
  decide +kernel
theorem c2369tr_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369tr.values = true := by
  decide +kernel
theorem c2369t_closed : every (GhostNGram.checkLocal c2369M c2369S 1) c2369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2369tl c2369tr (by decide +kernel) c2369tl_closed c2369tr_closed
noncomputable def c2369 : VerifiedNonhalting4 := ⟨c2369M,
  GhostNGram.check_neverHalts c2369M c2369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2369t_closed)⟩
noncomputable def c2370M : Machine 4 := unpackMachine4 7810279497
noncomputable def c2370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf2c3c700dc0c7f3c00c40f1ccf3c3c0cf303c00c003c30f0f3c
noncomputable def c2370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccff30fc03330cc0f000cff2ffc83f233cbcf2cfc8c03
noncomputable def c2370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2370tl c2370tr
noncomputable def c2370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2370t⟩
theorem c2370tl_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tl.values = true := by
  decide +kernel
theorem c2370tr_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370tr.values = true := by
  decide +kernel
theorem c2370t_closed : every (GhostNGram.checkLocal c2370M c2370S 1) c2370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2370tl c2370tr (by decide +kernel) c2370tl_closed c2370tr_closed
noncomputable def c2370 : VerifiedNonhalting4 := ⟨c2370M,
  GhostNGram.check_neverHalts c2370M c2370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2370t_closed)⟩
noncomputable def c2371M : Machine 4 := unpackMachine4 7810295497
noncomputable def c2371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3333f30d03343f20cf00f100c0c300cc300d
noncomputable def c2371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2371t⟩
theorem c2371t_closed : every (GhostNGram.checkLocal c2371M c2371S 1) c2371t.values = true := by
  decide +kernel
noncomputable def c2371 : VerifiedNonhalting4 := ⟨c2371M,
  GhostNGram.check_neverHalts c2371M c2371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2371t_closed)⟩
noncomputable def c2372M : Machine 4 := unpackMachine4 7810351497
noncomputable def c2372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c32c0c40f1c3c733c3cf3c3c00c0c3c0cf3f3c
noncomputable def c2372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccc3f30fc0f3fcbff2f3c83f2cfcbc03
noncomputable def c2372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2372tl c2372tr
noncomputable def c2372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2372t⟩
theorem c2372tl_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tl.values = true := by
  decide +kernel
theorem c2372tr_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372tr.values = true := by
  decide +kernel
theorem c2372t_closed : every (GhostNGram.checkLocal c2372M c2372S 1) c2372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2372tl c2372tr (by decide +kernel) c2372tl_closed c2372tr_closed
noncomputable def c2372 : VerifiedNonhalting4 := ⟨c2372M,
  GhostNGram.check_neverHalts c2372M c2372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2372t_closed)⟩
noncomputable def c2373M : Machine 4 := unpackMachine4 7810375497
noncomputable def c2373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cfc3333c3f20ff73fd330f03d03c43f13fc003033c03f00cf30fd
noncomputable def c2373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2373t⟩
theorem c2373t_closed : every (GhostNGram.checkLocal c2373M c2373S 1) c2373t.values = true := by
  decide +kernel
noncomputable def c2373 : VerifiedNonhalting4 := ⟨c2373M,
  GhostNGram.check_neverHalts c2373M c2373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2373t_closed)⟩
noncomputable def c2374M : Machine 4 := unpackMachine4 7880647497
noncomputable def c2374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c80f200c40f1c3c733c3cf303c00c003c0cf3f3c
noncomputable def c2374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccc3f30cc0fffcb00e0fcb3f23fc8c03
noncomputable def c2374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2374tl c2374tr
noncomputable def c2374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2374t⟩
theorem c2374tl_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tl.values = true := by
  decide +kernel
theorem c2374tr_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374tr.values = true := by
  decide +kernel
theorem c2374t_closed : every (GhostNGram.checkLocal c2374M c2374S 1) c2374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2374tl c2374tr (by decide +kernel) c2374tl_closed c2374tr_closed
noncomputable def c2374 : VerifiedNonhalting4 := ⟨c2374M,
  GhostNGram.check_neverHalts c2374M c2374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2374t_closed)⟩
noncomputable def c2375M : Machine 4 := unpackMachine4 7887047497
noncomputable def c2375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f100cb0323cf3f3c00c033cccf00f1
noncomputable def c2375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf330fcc3333c0033fcbff2c038c03
noncomputable def c2375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2375tl c2375tr
noncomputable def c2375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2375t⟩
theorem c2375tl_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tl.values = true := by
  decide +kernel
theorem c2375tr_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375tr.values = true := by
  decide +kernel
theorem c2375t_closed : every (GhostNGram.checkLocal c2375M c2375S 1) c2375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2375tl c2375tr (by decide +kernel) c2375tl_closed c2375tr_closed
noncomputable def c2375 : VerifiedNonhalting4 := ⟨c2375M,
  GhostNGram.check_neverHalts c2375M c2375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2375t_closed)⟩
noncomputable def c2376M : Machine 4 := unpackMachine4 7896647497
noncomputable def c2376tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc730310f0c73c31330f0033c000c0c03c030f03031
noncomputable def c2376tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2303c80cf2333c8cc32cccc400f1300c8c332
noncomputable def c2376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c2376tll c2376tlr
noncomputable def c2376trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccc0f3003cf00c3303303380cce33038c30e00338ccce
noncomputable def c2376trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf0cc3f330f0c33f300fcc30c3cc3cf30f3c0f
noncomputable def c2376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c2376trl c2376trr
noncomputable def c2376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c2376tl c2376tr
noncomputable def c2376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c2376t⟩
theorem c2376tll_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376tll.values = true := by
  decide +kernel
theorem c2376tlr_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376tlr.values = true := by
  decide +kernel
theorem c2376tl_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c2376tll c2376tlr (by decide +kernel) c2376tll_closed c2376tlr_closed
theorem c2376trl_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376trl.values = true := by
  decide +kernel
theorem c2376trr_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376trr.values = true := by
  decide +kernel
theorem c2376tr_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c2376trl c2376trr (by decide +kernel) c2376trl_closed c2376trr_closed
theorem c2376t_closed : every (GhostNGram.checkLocal c2376M c2376S 2) c2376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c2376tl c2376tr (by decide +kernel) c2376tl_closed c2376tr_closed
noncomputable def c2376 : VerifiedNonhalting4 := ⟨c2376M,
  GhostNGram.check_neverHalts c2376M c2376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2376t_closed)⟩
noncomputable def c2377M : Machine 4 := unpackMachine4 7928647497
noncomputable def c2377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3f0cccfcffb0fe0ff8cc30fc83f13fc40f100c033c33c703e
noncomputable def c2377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2377t⟩
theorem c2377t_closed : every (GhostNGram.checkLocal c2377M c2377S 1) c2377t.values = true := by
  decide +kernel
noncomputable def c2377 : VerifiedNonhalting4 := ⟨c2377M,
  GhostNGram.check_neverHalts c2377M c2377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2377t_closed)⟩
noncomputable def c2378M : Machine 4 := unpackMachine4 7938255497
noncomputable def c2378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcdc3340f13cf3f3cc3c703c0cf3c3000c0c3000f333c
noncomputable def c2378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcc3300ccc3c03fff2000f3f2f3343f23fcb003
noncomputable def c2378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2378tl c2378tr
noncomputable def c2378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2378t⟩
theorem c2378tl_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tl.values = true := by
  decide +kernel
theorem c2378tr_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378tr.values = true := by
  decide +kernel
theorem c2378t_closed : every (GhostNGram.checkLocal c2378M c2378S 1) c2378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2378tl c2378tr (by decide +kernel) c2378tl_closed c2378tr_closed
noncomputable def c2378 : VerifiedNonhalting4 := ⟨c2378M,
  GhostNGram.check_neverHalts c2378M c2378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2378t_closed)⟩
noncomputable def c2379M : Machine 4 := unpackMachine4 7938263497
noncomputable def c2379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33700d03370f100c40f10034f3c0cf333c00f003030c3c30c0f3f3c
noncomputable def c2379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc0f333fcc3300ccc3c03c0033fcbff20fcbccd03cb0f2cfcb003
noncomputable def c2379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2379tl c2379tr
noncomputable def c2379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2379t⟩
theorem c2379tl_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tl.values = true := by
  decide +kernel
theorem c2379tr_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379tr.values = true := by
  decide +kernel
theorem c2379t_closed : every (GhostNGram.checkLocal c2379M c2379S 1) c2379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2379tl c2379tr (by decide +kernel) c2379tl_closed c2379tr_closed
noncomputable def c2379 : VerifiedNonhalting4 := ⟨c2379M,
  GhostNGram.check_neverHalts c2379M c2379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2379t_closed)⟩
noncomputable def c2380M : Machine 4 := unpackMachine4 7938279497
noncomputable def c2380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333ccc3003f00f03c40cd00c0c300cf03f2
noncomputable def c2380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2380t⟩
theorem c2380t_closed : every (GhostNGram.checkLocal c2380M c2380S 1) c2380t.values = true := by
  decide +kernel
noncomputable def c2380 : VerifiedNonhalting4 := ⟨c2380M,
  GhostNGram.check_neverHalts c2380M c2380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2380t_closed)⟩
noncomputable def c2381M : Machine 4 := unpackMachine4 7938295497
noncomputable def c2381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330f333c3f2330f00f0cf00f100c0c300cc00cd
noncomputable def c2381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2381t⟩
theorem c2381t_closed : every (GhostNGram.checkLocal c2381M c2381S 1) c2381t.values = true := by
  decide +kernel
noncomputable def c2381 : VerifiedNonhalting4 := ⟨c2381M,
  GhostNGram.check_neverHalts c2381M c2381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2381t_closed)⟩
noncomputable def c2382M : Machine 4 := unpackMachine4 7938311497
noncomputable def c2382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f2330f00f03c40cd00c0c300cf0332
noncomputable def c2382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2382t⟩
theorem c2382t_closed : every (GhostNGram.checkLocal c2382M c2382S 1) c2382t.values = true := by
  decide +kernel
noncomputable def c2382 : VerifiedNonhalting4 := ⟨c2382M,
  GhostNGram.check_neverHalts c2382M c2382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2382t_closed)⟩
noncomputable def c2383M : Machine 4 := unpackMachine4 7938319497
noncomputable def c2383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03cccf030ccc3003c0cd0fc833c00c0c3003c4303
noncomputable def c2383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2383t⟩
theorem c2383t_closed : every (GhostNGram.checkLocal c2383M c2383S 1) c2383t.values = true := by
  decide +kernel
noncomputable def c2383 : VerifiedNonhalting4 := ⟨c2383M,
  GhostNGram.check_neverHalts c2383M c2383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2383t_closed)⟩
noncomputable def c2384M : Machine 4 := unpackMachine4 7938335497
noncomputable def c2384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f40f13cf3f3cc3c7c3c0cf3c3000c0c3030f333c
noncomputable def c2384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fcc3f00ccc3c03fff2000f3f2f3f43f23fcb003
noncomputable def c2384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2384tl c2384tr
noncomputable def c2384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2384t⟩
theorem c2384tl_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tl.values = true := by
  decide +kernel
theorem c2384tr_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384tr.values = true := by
  decide +kernel
theorem c2384t_closed : every (GhostNGram.checkLocal c2384M c2384S 1) c2384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2384tl c2384tr (by decide +kernel) c2384tl_closed c2384tr_closed
noncomputable def c2384 : VerifiedNonhalting4 := ⟨c2384M,
  GhostNGram.check_neverHalts c2384M c2384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2384t_closed)⟩
noncomputable def c2385M : Machine 4 := unpackMachine4 7938359497
noncomputable def c2385tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40fdc3f40f13cf3f3cc3c433c30f3c3c00f003030c3c30c0f333c
noncomputable def c2385tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfc03ccc3f30cc0f300c003c00cff20fcb3f2ffcbc03
noncomputable def c2385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2385tl c2385tr
noncomputable def c2385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2385t⟩
theorem c2385tl_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tl.values = true := by
  decide +kernel
theorem c2385tr_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385tr.values = true := by
  decide +kernel
theorem c2385t_closed : every (GhostNGram.checkLocal c2385M c2385S 1) c2385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2385tl c2385tr (by decide +kernel) c2385tl_closed c2385tr_closed
noncomputable def c2385 : VerifiedNonhalting4 := ⟨c2385M,
  GhostNGram.check_neverHalts c2385M c2385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2385t_closed)⟩
noncomputable def c2386M : Machine 4 := unpackMachine4 7938375497
noncomputable def c2386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f10fc43f000c0c303cc033c
noncomputable def c2386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccfcf3f30f330cfc3c03f0cf
noncomputable def c2386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2386tl c2386tr
noncomputable def c2386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2386t⟩
theorem c2386tl_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tl.values = true := by
  decide +kernel
theorem c2386tr_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386tr.values = true := by
  decide +kernel
theorem c2386t_closed : every (GhostNGram.checkLocal c2386M c2386S 1) c2386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2386tl c2386tr (by decide +kernel) c2386tl_closed c2386tr_closed
noncomputable def c2386 : VerifiedNonhalting4 := ⟨c2386M,
  GhostNGram.check_neverHalts c2386M c2386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2386t_closed)⟩
noncomputable def c2387M : Machine 4 := unpackMachine4 7938383497
noncomputable def c2387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cccfcf3f30f3f0f00fc33c3f20fc40fd0cf003030c0f3003c4cc3
noncomputable def c2387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2387t⟩
theorem c2387t_closed : every (GhostNGram.checkLocal c2387M c2387S 1) c2387t.values = true := by
  decide +kernel
noncomputable def c2387 : VerifiedNonhalting4 := ⟨c2387M,
  GhostNGram.check_neverHalts c2387M c2387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2387t_closed)⟩
noncomputable def c2388M : Machine 4 := unpackMachine4 7938391497
noncomputable def c2388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc8cc3c03c0f100c0c300cf00fd
noncomputable def c2388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2388t⟩
theorem c2388t_closed : every (GhostNGram.checkLocal c2388M c2388S 1) c2388t.values = true := by
  decide +kernel
noncomputable def c2388 : VerifiedNonhalting4 := ⟨c2388M,
  GhostNGram.check_neverHalts c2388M c2388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2388t_closed)⟩
noncomputable def c2389M : Machine 4 := unpackMachine4 7938399497
noncomputable def c2389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf333f00f330c3c3cc3c0f103f433000c0c300cf03f2
noncomputable def c2389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2389t⟩
theorem c2389t_closed : every (GhostNGram.checkLocal c2389M c2389S 1) c2389t.values = true := by
  decide +kernel
noncomputable def c2389 : VerifiedNonhalting4 := ⟨c2389M,
  GhostNGram.check_neverHalts c2389M c2389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2389t_closed)⟩
noncomputable def c2390M : Machine 4 := unpackMachine4 8386279497
noncomputable def c2390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf003f00ff0cfccd0fc8cf3033433c03c7c3000c0c30f0f0ccd
noncomputable def c2390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2390t⟩
theorem c2390t_closed : every (GhostNGram.checkLocal c2390M c2390S 1) c2390t.values = true := by
  decide +kernel
noncomputable def c2390 : VerifiedNonhalting4 := ⟨c2390M,
  GhostNGram.check_neverHalts c2390M c2390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2390t_closed)⟩
noncomputable def c2391M : Machine 4 := unpackMachine4 8386295497
noncomputable def c2391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ccccff0cfccd0fc8cf303c4f3cfcf3c3c00c3c300cf0ccd
noncomputable def c2391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2391t⟩
theorem c2391t_closed : every (GhostNGram.checkLocal c2391M c2391S 1) c2391t.values = true := by
  decide +kernel
noncomputable def c2391 : VerifiedNonhalting4 := ⟨c2391M,
  GhostNGram.check_neverHalts c2391M c2391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2391t_closed)⟩
noncomputable def c2392M : Machine 4 := unpackMachine4 8386303497
noncomputable def c2392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf0c3cf0f033cf3c3ff000c3c30fcc003c
noncomputable def c2392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d03c400df3f3ffc00c4c0d
noncomputable def c2392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2392tll c2392tlr
noncomputable def c2392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfc333ccff3303c83f2f334fcdff34c33
noncomputable def c2392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff03cf0f3fcfff3303ff0f
noncomputable def c2392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2392trl c2392trr
noncomputable def c2392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2392tl c2392tr
noncomputable def c2392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2392t⟩
theorem c2392tll_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tll.values = true := by
  decide +kernel
theorem c2392tlr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tlr.values = true := by
  decide +kernel
theorem c2392tl_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2392tll c2392tlr (by decide +kernel) c2392tll_closed c2392tlr_closed
theorem c2392trl_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392trl.values = true := by
  decide +kernel
theorem c2392trr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392trr.values = true := by
  decide +kernel
theorem c2392tr_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2392trl c2392trr (by decide +kernel) c2392trl_closed c2392trr_closed
theorem c2392t_closed : every (GhostNGram.checkLocal c2392M c2392S 1) c2392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2392tl c2392tr (by decide +kernel) c2392tl_closed c2392tr_closed
noncomputable def c2392 : VerifiedNonhalting4 := ⟨c2392M,
  GhostNGram.check_neverHalts c2392M c2392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2392t_closed)⟩
noncomputable def c2393M : Machine 4 := unpackMachine4 8386319497
noncomputable def c2393tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f003c30f3cf000c3c30fcc3ff0
noncomputable def c2393tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337ffc3cf3f3cf3f00f1
noncomputable def c2393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2393tll c2393tlr
noncomputable def c2393trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcccf3f3ccf330fc8c33f0cff33
noncomputable def c2393trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c2393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c2393trl c2393trr
noncomputable def c2393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2393tl c2393tr
noncomputable def c2393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2393t⟩
theorem c2393tll_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tll.values = true := by
  decide +kernel
theorem c2393tlr_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tlr.values = true := by
  decide +kernel
theorem c2393tl_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2393tll c2393tlr (by decide +kernel) c2393tll_closed c2393tlr_closed
theorem c2393trl_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393trl.values = true := by
  decide +kernel
theorem c2393trr_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393trr.values = true := by
  decide +kernel
theorem c2393tr_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c2393trl c2393trr (by decide +kernel) c2393trl_closed c2393trr_closed
theorem c2393t_closed : every (GhostNGram.checkLocal c2393M c2393S 1) c2393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2393tl c2393tr (by decide +kernel) c2393tl_closed c2393tr_closed
noncomputable def c2393 : VerifiedNonhalting4 := ⟨c2393M,
  GhostNGram.check_neverHalts c2393M c2393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2393t_closed)⟩
noncomputable def c2394M : Machine 4 := unpackMachine4 8386375497
noncomputable def c2394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcfcf03fc3ff033c00c3c30f0f0f3c
noncomputable def c2394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fcf3333fc3333f7cfd0fc8cf3
noncomputable def c2394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2394tl c2394tr
noncomputable def c2394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2394t⟩
theorem c2394tl_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tl.values = true := by
  decide +kernel
theorem c2394tr_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394tr.values = true := by
  decide +kernel
theorem c2394t_closed : every (GhostNGram.checkLocal c2394M c2394S 1) c2394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2394tl c2394tr (by decide +kernel) c2394tl_closed c2394tr_closed
noncomputable def c2394 : VerifiedNonhalting4 := ⟨c2394M,
  GhostNGram.check_neverHalts c2394M c2394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2394t_closed)⟩
noncomputable def c2395M : Machine 4 := unpackMachine4 8386383497
noncomputable def c2395tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40f1f3f3ffc0fc433c3cf0c3c00c3c30f0f3f3c
noncomputable def c2395tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccfffcfc0ff33ccf3f3cc3f23ff7ffdf0ccff3
noncomputable def c2395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2395tl c2395tr
noncomputable def c2395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2395t⟩
theorem c2395tl_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tl.values = true := by
  decide +kernel
theorem c2395tr_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395tr.values = true := by
  decide +kernel
theorem c2395t_closed : every (GhostNGram.checkLocal c2395M c2395S 1) c2395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2395tl c2395tr (by decide +kernel) c2395tl_closed c2395tr_closed
noncomputable def c2395 : VerifiedNonhalting4 := ⟨c2395M,
  GhostNGram.check_neverHalts c2395M c2395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2395t_closed)⟩
noncomputable def c2396M : Machine 4 := unpackMachine4 8386399497
noncomputable def c2396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f40f133f7cfc3cf3f3cfff3c3cffc0c3cfcc0030f0c0330f3c033c
noncomputable def c2396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fc0ffc3fccf3fcccf3f3cfc33fff43f2fccfff3
noncomputable def c2396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2396tl c2396tr
noncomputable def c2396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2396t⟩
theorem c2396tl_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tl.values = true := by
  decide +kernel
theorem c2396tr_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396tr.values = true := by
  decide +kernel
theorem c2396t_closed : every (GhostNGram.checkLocal c2396M c2396S 1) c2396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2396tl c2396tr (by decide +kernel) c2396tl_closed c2396tr_closed
noncomputable def c2396 : VerifiedNonhalting4 := ⟨c2396M,
  GhostNGram.check_neverHalts c2396M c2396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2396t_closed)⟩
noncomputable def c2397M : Machine 4 := unpackMachine4 8450383497
noncomputable def c2397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3fccccf0fc8ffdfff4cf3f3f7c3d33f40f100c033c0fc43fd
noncomputable def c2397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2397t⟩
theorem c2397t_closed : every (GhostNGram.checkLocal c2397M c2397S 1) c2397t.values = true := by
  decide +kernel
noncomputable def c2397 : VerifiedNonhalting4 := ⟨c2397M,
  GhostNGram.check_neverHalts c2397M c2397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2397t_closed)⟩
noncomputable def c2398M : Machine 4 := unpackMachine4 8450399497
noncomputable def c2398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8cf303c40300cf3c3d
noncomputable def c2398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2398t⟩
theorem c2398t_closed : every (GhostNGram.checkLocal c2398M c2398S 1) c2398t.values = true := by
  decide +kernel
noncomputable def c2398 : VerifiedNonhalting4 := ⟨c2398M,
  GhostNGram.check_neverHalts c2398M c2398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2398t_closed)⟩
noncomputable def c2399M : Machine 4 := unpackMachine4 8520647497
noncomputable def c2399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf33cfc0ff03bcf20fcbc33f0cb03103c7c3c00c0c3c0cf0cf2
noncomputable def c2399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2399t⟩
theorem c2399t_closed : every (GhostNGram.checkLocal c2399M c2399S 1) c2399t.values = true := by
  decide +kernel
noncomputable def c2399 : VerifiedNonhalting4 := ⟨c2399M,
  GhostNGram.check_neverHalts c2399M c2399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2399t_closed)⟩
noncomputable def c2400M : Machine 4 := unpackMachine4 8527047497
noncomputable def c2400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f130cbc323cf3f3c00c033cccf00f1
noncomputable def c2400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33cfcf3333f0333fcbff2f03bc33
noncomputable def c2400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2400tl c2400tr
noncomputable def c2400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2400t⟩
theorem c2400tl_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tl.values = true := by
  decide +kernel
theorem c2400tr_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400tr.values = true := by
  decide +kernel
theorem c2400t_closed : every (GhostNGram.checkLocal c2400M c2400S 1) c2400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2400tl c2400tr (by decide +kernel) c2400tl_closed c2400tr_closed
noncomputable def c2400 : VerifiedNonhalting4 := ⟨c2400M,
  GhostNGram.check_neverHalts c2400M c2400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2400t_closed)⟩
noncomputable def c2401M : Machine 4 := unpackMachine4 8543047497
noncomputable def c2401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf303fc0ff0cfc0e30cccf3f0c833c03c4c3c00c003cf0f03f2
noncomputable def c2401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2401t⟩
theorem c2401t_closed : every (GhostNGram.checkLocal c2401M c2401S 1) c2401t.values = true := by
  decide +kernel
noncomputable def c2401 : VerifiedNonhalting4 := ⟨c2401M,
  GhostNGram.check_neverHalts c2401M c2401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2401t_closed)⟩
noncomputable def c2402M : Machine 4 := unpackMachine4 8575047497
noncomputable def c2402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccff0f8cf303c40300cf03f2
noncomputable def c2402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c2402t⟩
theorem c2402t_closed : every (GhostNGram.checkLocal c2402M c2402S 1) c2402t.values = true := by
  decide +kernel
noncomputable def c2402 : VerifiedNonhalting4 := ⟨c2402M,
  GhostNGram.check_neverHalts c2402M c2402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2402t_closed)⟩
noncomputable def c2403M : Machine 4 := unpackMachine4 7810311597
noncomputable def c2403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd0c3733103c70f10cf0f3c00c033030f3031
noncomputable def c2403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc0ffc3c0cf300cf0333c83f23fc80c3
noncomputable def c2403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2403tl c2403tr
noncomputable def c2403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c2403t⟩
theorem c2403tl_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tl.values = true := by
  decide +kernel
theorem c2403tr_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403tr.values = true := by
  decide +kernel
theorem c2403t_closed : every (GhostNGram.checkLocal c2403M c2403S 1) c2403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2403tl c2403tr (by decide +kernel) c2403tl_closed c2403tr_closed
noncomputable def c2403 : VerifiedNonhalting4 := ⟨c2403M,
  GhostNGram.check_neverHalts c2403M c2403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2403t_closed)⟩
noncomputable def c2404M : Machine 4 := unpackMachine4 7810351597
noncomputable def c2404tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f2003c40cf100cf43c3c000c003300c0f0033c
noncomputable def c2404tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c00cf0c33cfc0f00fc80cc33c03cf30f
noncomputable def c2404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2404tl c2404tr
noncomputable def c2404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c2404t⟩
theorem c2404tl_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tl.values = true := by
  decide +kernel
theorem c2404tr_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404tr.values = true := by
  decide +kernel
theorem c2404t_closed : every (GhostNGram.checkLocal c2404M c2404S 2) c2404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2404tl c2404tr (by decide +kernel) c2404tl_closed c2404tr_closed
noncomputable def c2404 : VerifiedNonhalting4 := ⟨c2404M,
  GhostNGram.check_neverHalts c2404M c2404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2404t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
