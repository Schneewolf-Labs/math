import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c187M : Machine 4 := unpackMachine4 21639117217
noncomputable def c187tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f00f3c33cf00cfc330f0000c000f00c3c00cf0
noncomputable def c187tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc003403f100034cf31cffc0c031330c400f1
noncomputable def c187tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c187tlll c187tllr
noncomputable def c187tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34cf0d00f340f0d030370c0d330370f0d
noncomputable def c187tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330830c2cc30b3f0233f373002cf00800c2
noncomputable def c187tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c187tlrl c187tlrr
noncomputable def c187tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c187tll c187tlr
noncomputable def c187trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ce0f03800ce3033b3fc2cf30b33c20ff08300e
noncomputable def c187trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330cf3033030ccc033333383cce000cc3033
noncomputable def c187trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c187trll c187trlr
noncomputable def c187trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3f333fcc3f33cf0cc0f3333ccf3f33
noncomputable def c187trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcccff30ffccf3f030fccc3f03cfcc0ff
noncomputable def c187trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c187trrl c187trrr
noncomputable def c187tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15411) c187trl c187trr
noncomputable def c187t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c187tl c187tr
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 4 3 2 0xcc3300), c187t⟩
theorem c187tlll_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tlll.values = true := by
  decide +kernel
theorem c187tllr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tllr.values = true := by
  decide +kernel
theorem c187tll_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c187tlll c187tllr (by decide +kernel) c187tlll_closed c187tllr_closed
theorem c187tlrl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tlrl.values = true := by
  decide +kernel
theorem c187tlrr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tlrr.values = true := by
  decide +kernel
theorem c187tlr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c187tlrl c187tlrr (by decide +kernel) c187tlrl_closed c187tlrr_closed
theorem c187tl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c187tll c187tlr (by decide +kernel) c187tll_closed c187tlr_closed
theorem c187trll_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trll.values = true := by
  decide +kernel
theorem c187trlr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trlr.values = true := by
  decide +kernel
theorem c187trl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c187trll c187trlr (by decide +kernel) c187trll_closed c187trlr_closed
theorem c187trrl_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trrl.values = true := by
  decide +kernel
theorem c187trrr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trrr.values = true := by
  decide +kernel
theorem c187trr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c187trrl c187trrr (by decide +kernel) c187trrl_closed c187trrr_closed
theorem c187tr_closed : every (GhostNGram.checkLocal c187M c187S 2) c187tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15411) c187trl c187trr (by decide +kernel) c187trl_closed c187trr_closed
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 2) c187t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c187tl c187tr (by decide +kernel) c187tl_closed c187tr_closed
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 21639173217
noncomputable def c188tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c0fdcffc0c031003c733f003fc330f0000c030f00cfc03ff0
noncomputable def c188tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc033300fc300e0cf383fcecc00830c230ff40ffd33ff730c2
noncomputable def c188t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c188tl c188tr
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c188t⟩
theorem c188tl_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tl.values = true := by
  decide +kernel
theorem c188tr_closed : every (GhostNGram.checkLocal c188M c188S 2) c188tr.values = true := by
  decide +kernel
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 2) c188t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c188tl c188tr (by decide +kernel) c188tl_closed c188tr_closed
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 21639197217
noncomputable def c189tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1cffc0c031003c40ff0000c030f0cc3c03ff0
noncomputable def c189tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c233ff730020c3080ffd00ff703fd30ff70ffd
noncomputable def c189tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c189tll c189tlr
noncomputable def c189trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f333f383fce300cc33ce0ff0b3fc20c0380fce
noncomputable def c189trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff00ffcc3ff03fff3ff303fcccff30ffccc03f
noncomputable def c189tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209907) c189trl c189trr
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c189t⟩
theorem c189tll_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tll.values = true := by
  decide +kernel
theorem c189tlr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tlr.values = true := by
  decide +kernel
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c189tll c189tlr (by decide +kernel) c189tll_closed c189tlr_closed
theorem c189trl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trl.values = true := by
  decide +kernel
theorem c189trr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189trr.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209907) c189trl c189trr (by decide +kernel) c189trl_closed c189trr_closed
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 2) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 25479093217
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cdff3c400cdcf3c40cf10f3c4fcf1303c4c031003c4c330000c00330f0cc3c0f1
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3ccc03f300ccc3cef0f3830f3fcc38330e3cc38300e0c30b30c2cc03803ce
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 2) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 2) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 2503045237
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf303b03333cc0f1c3c40cc00c000cc0c4c02
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 1) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 2503045277
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3f0330038c0e33cc0f1c3c403100c00ccc0c4c02
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 2503045297
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfc0cccf3003f0f1300b03100c00cc03c4c0e
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 2503045337
noncomputable def c194tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf1cf3c7c0f1003c4c0f1033c400ccc0330c330000c00330f0cc0c031
noncomputable def c194tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cff0f3f30f3300cc30f300f3c330e3cc38300eff3c73002cc03bf30e
noncomputable def c194t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64753) c194tl c194tr
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c194t⟩
theorem c194tl_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tl.values = true := by
  decide +kernel
theorem c194tr_closed : every (GhostNGram.checkLocal c194M c194S 2) c194tr.values = true := by
  decide +kernel
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 2) c194t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64753) c194tl c194tr (by decide +kernel) c194tl_closed c194tr_closed
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 2503045357
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc03c3cfc0cccc23038cf3c3c733103c703100c00cc0cc4c02
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 2503045477
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3cc0ec0cccf303c70f100c00fcc0c4c02
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 2503045497
noncomputable def c197tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b0f133c7cf1c3f303100c303003f00f1
noncomputable def c197tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fcf3f03b03333ccc0f
noncomputable def c197t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c197tl c197tr
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c197t⟩
theorem c197tl_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tl.values = true := by
  decide +kernel
theorem c197tr_closed : every (GhostNGram.checkLocal c197M c197S 1) c197tr.values = true := by
  decide +kernel
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c197tl c197tr (by decide +kernel) c197tl_closed c197tr_closed
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 2503045577
noncomputable def c198tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c2c3c4c02030b03100c003c03f00f1
noncomputable def c198tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3c0cf0f3ccf3cf08c0ec0cc00f
noncomputable def c198t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c198tl c198tr
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c198t⟩
theorem c198tl_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tl.values = true := by
  decide +kernel
theorem c198tr_closed : every (GhostNGram.checkLocal c198M c198S 1) c198tr.values = true := by
  decide +kernel
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c198tl c198tr (by decide +kernel) c198tl_closed c198tr_closed
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 3783093217
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcf1ff3c43cf1f03c40cf1cf3c4c031003c4c330000c00330f0cc0c0f1
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cff0f3f30f3300cc30f300f3c330e3cc38300ec03373002cc03bf30e
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 205) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 205) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 5063053217
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf033b03333cc00d30080f100c3031c3c4c0e
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 5063093217
noncomputable def c201tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303bcf10034c0203c70f100c3030c0c4cf1
noncomputable def c201tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccf3033b0cec0cfcf3
noncomputable def c201t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c201tl c201tr
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c201t⟩
theorem c201tl_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tl.values = true := by
  decide +kernel
theorem c201tr_closed : every (GhostNGram.checkLocal c201M c201S 1) c201tr.values = true := by
  decide +kernel
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c201tl c201tr (by decide +kernel) c201tl_closed c201tr_closed
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 5063173217
noncomputable def c202tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x158d5a554ec0000ba50001568ca0405500002810000000ca0400055b5695000b1ac6aa0aad8011aa8000adac6aa000046ad1800000000060000036ad180000b1ab6aa0aa70017ae0
noncomputable def c202tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15404cdc5caa2800999b2ab6005d558002c6ad50e2a9c00271394530000483000a000143805502356ed2a8a0000c0805502f5db9015408d62d405556358b556d40002374002b6ad50e
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22906886325) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x5eb1a8235ab6b1ac5b5880118d5adab40048000), (unpackWindows 6 3 5 0xaad954e015455140028000), c202t⟩
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  decide +kernel
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22906886325) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 8903061217
noncomputable def c203tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c700313fcc3ff30300c7cf300fcc30f30000c00f3033cc33f30
noncomputable def c203tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00d03c34c3f100fc703f1f0fc73cf13f3c7ccf1c33c4ccf10f3c7fcf1
noncomputable def c203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c203tll c203tlr
noncomputable def c203trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330020c03bfccdcf334fccd0c008cccdf33340ccd33c37cf0dc33343ccd
noncomputable def c203trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30f3fc3cfcc3cc03cfc0f3f30ce300cfff0ecfc38ff0e0c33830f3
noncomputable def c203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c203trl c203trr
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200461) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c203t⟩
theorem c203tll_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tll.values = true := by
  decide +kernel
theorem c203tlr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tlr.values = true := by
  decide +kernel
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c203tll c203tlr (by decide +kernel) c203tll_closed c203tlr_closed
theorem c203trl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trl.values = true := by
  decide +kernel
theorem c203trr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trr.values = true := by
  decide +kernel
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c203trl c203trr (by decide +kernel) c203trl_closed c203trr_closed
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200461) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 8903069217
noncomputable def c204tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1975d9140c56679fb9045599e7ee40c55679fb90001975e2c40c50135fb9045559e7ee79ae0000d250000000ca0400055d761500233cbaea00000000180000a9abaea00064f2eba801540000a055fe0000d25
noncomputable def c204tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8cf2e55e00189ab95780064f2e55eff340027958002800050ed73400279598af8009e56d7340000c095fe6679d4d2a8a0000c095fe5679d4d57f804d75379ae5679d4de6b999e7537fcd0000302
noncomputable def c204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3963719212365) c204tll c204tlr
noncomputable def c204trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15fe01359ebff340026a6f9ae01359eb2a8a0026a6f9a30000483015404d5c5f5cd0009a9b8abf3ccf99bfcd4f33e6662bf3ccf99a2afa6b3e66ff349acf9998afa6b3e66d7353ccf9994530000483
noncomputable def c204trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x115667977f045559e5dfc0c5667977f8abf3ccf3cffcd4f33cf362bf3ccf3cc0c5567977f8abe9acf3cffcd26b3cf362be9acf3cd5fe66799eb57f959e67af9ae66799ebd7349acf3cf5cd4f33cf3
noncomputable def c204tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3963808618987) c204trl c204trr
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3697202118246) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6679acf204d6799a6b39e5c9ab80048000), (unpackWindows 14 3 5 0x22afb15f57f9cd73fcd6b9a00220030115018a015455140028000), c204t⟩
theorem c204tll_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tll.values = true := by
  decide +kernel
theorem c204tlr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tlr.values = true := by
  decide +kernel
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3963719212365) c204tll c204tlr (by decide +kernel) c204tll_closed c204tlr_closed
theorem c204trl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204trl.values = true := by
  decide +kernel
theorem c204trr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204trr.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3963808618987) c204trl c204trr (by decide +kernel) c204trl_closed c204trr_closed
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3697202118246) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
