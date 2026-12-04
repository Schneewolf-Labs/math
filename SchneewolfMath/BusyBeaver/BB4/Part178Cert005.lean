import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c256M : Machine 4 := unpackMachine4 23277837217
noncomputable def c256tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x172d9aeebe001566bbaf837059aeebe05c966bbaf837058006bc80000000060000051a61800156001ae817258006bc8
noncomputable def c256tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ae4035e8b400280d7a2d96e0035e8b40000003281dc16ebbaf81725baeebe05cb6ebbaf8000034c3281
noncomputable def c256tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23013026784) c256tlll c256tllr
noncomputable def c256tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x82e5775e9b64b95dd7a2d2ae5775e9b4ab95dd7a2d92e4035e8b4002ddd7a2d96e1775e8b60b95dd7a2d
noncomputable def c256tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2ae4ebd36d8002d1a658e2ae46bd36d80005e8d3022ad00000c0a0b9000030292e40000c08002800058e
noncomputable def c256tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523660122733) c256tlrl c256tlrr
noncomputable def c256tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248684698157) c256tll c256tlr
noncomputable def c256trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20b900065de92f1775dd4a5bc5dd775296e00019778abc5dd775282f0035dd4a4bc00d775296f0035dd4a0bc5dd7752
noncomputable def c256trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6bd1a5e4b93aee5de0156000100e5b83aee5de96e06bb977a0b91aee5de92e46bb977a0b93aee5de
noncomputable def c256trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2523561747934) c256trll c256trlr
noncomputable def c256trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5cb66bd310f705ddd793b5c97775e4ef70580d793bdc16000246d725800091b01577a3646d72580d793b
noncomputable def c256trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5cb7775e14d725baf4c4b5cb6035e14c055baf4c4b01566bd312f7059af4c4b5c966bd312f705baf4c4b
noncomputable def c256trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1592823598147) c256trrl c256trrr
noncomputable def c256tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61818519) c256trl c256trr
noncomputable def c256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737661515602) c256tl c256tr
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2eeb80d775e86bd1d771aeebd1b46980030000), (unpackWindows 10 3 5 0x172dc97282e455ca5b82e4bdc1602ac0028000), c256t⟩
theorem c256tlll_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tlll.values = true := by
  decide +kernel
theorem c256tllr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tllr.values = true := by
  decide +kernel
theorem c256tll_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23013026784) c256tlll c256tllr (by decide +kernel) c256tlll_closed c256tllr_closed
theorem c256tlrl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tlrl.values = true := by
  decide +kernel
theorem c256tlrr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tlrr.values = true := by
  decide +kernel
theorem c256tlr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523660122733) c256tlrl c256tlrr (by decide +kernel) c256tlrl_closed c256tlrr_closed
theorem c256tl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248684698157) c256tll c256tlr (by decide +kernel) c256tll_closed c256tlr_closed
theorem c256trll_closed : every (GhostNGram.checkLocal c256M c256S 2) c256trll.values = true := by
  decide +kernel
theorem c256trlr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256trlr.values = true := by
  decide +kernel
theorem c256trl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2523561747934) c256trll c256trlr (by decide +kernel) c256trll_closed c256trlr_closed
theorem c256trrl_closed : every (GhostNGram.checkLocal c256M c256S 2) c256trrl.values = true := by
  decide +kernel
theorem c256trrr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256trrr.values = true := by
  decide +kernel
theorem c256trr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1592823598147) c256trrl c256trrr (by decide +kernel) c256trrl_closed c256trrr_closed
theorem c256tr_closed : every (GhostNGram.checkLocal c256M c256S 2) c256tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61818519) c256trl c256trr (by decide +kernel) c256trl_closed c256trr_closed
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 2) c256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737661515602) c256tl c256tr (by decide +kernel) c256tl_closed c256tr_closed
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 237893237
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c00c30fdf0008303e0033003cc000c0f0300003000f1
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 2) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 237893357
noncomputable def c258tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf10c3f40c3100f30003103cc4000c03030fc30000c0f0303fcc00f0c
noncomputable def c258tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc033fc0c3c3e0cf08303e3c00fcf020fc0bcc02f000830020f00bc3c2
noncomputable def c258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c258tl c258tr
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c258t⟩
theorem c258tl_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tl.values = true := by
  decide +kernel
theorem c258tr_closed : every (GhostNGram.checkLocal c258M c258S 2) c258tr.values = true := by
  decide +kernel
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c258tl c258tr (by decide +kernel) c258tl_closed c258tr_closed
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 237893377
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfd00f3000f10c3f4fc30000c0f030030c0ff30
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff030f0f8f0033f00fc3c2f30080f02f3c08303e
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 2) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 237893437
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc0c3f0f0fcfc3f0f03c000c0f030fc0c3f03c
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf003fc3f7c0020c0f830fd3cff3f3fc003c4f0fd
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 2) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 237893457
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00fc0020c0f800f1000c0f03000ff030fd
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 2) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 2797901217
noncomputable def c262tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb3a1b798bdece86de62f4b3a65f98bd00006de5e5400280dbcb5ece997e62f40003f2f2810001bcbca067d98006dd8000000006000568006da00000000ca0400065f9795
noncomputable def c262tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9f66fcc7b44059ef31ed10166032fb467d980cbed10166fcc7b47b3eef2fccd2cfa036f334002ef2fccd2cfafcbf337b3ebf2fccd2cfbbcbf337b3e80dbccd
noncomputable def c262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737344717) c262tll c262tlr
noncomputable def c262trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xecfa001a6b8002e5f99beecec0000c08002800068e2cfa001a6b80599b797f59f666de5fd4059e5f97f52ce800197b7b3a00065ed9f6797e5fd4ad40000302
noncomputable def c262trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x166036e99e7d980dba679f66fcbe99c059ef2fa679f67bcbe99c05680004039f660002c6cb3e9b799c62cfb97e671bb3ee5f99c6ecfa6de6718059bf2fa67
noncomputable def c262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 699898302) c262trl c262trr
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2738560900817) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x36cdbce5f9de5efcbc0030000), (unpackWindows 7 3 5 0x1d9f4b3ecfb3016602b40028000), c262t⟩
theorem c262tll_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tll.values = true := by
  decide +kernel
theorem c262tlr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tlr.values = true := by
  decide +kernel
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737344717) c262tll c262tlr (by decide +kernel) c262tll_closed c262tlr_closed
theorem c262trl_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trl.values = true := by
  decide +kernel
theorem c262trr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262trr.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 2) c262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 699898302) c262trl c262trr (by decide +kernel) c262trl_closed c262trr_closed
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 2) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2738560900817) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 15597901217
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff7f3fdfc3f403fd0cff7f03d0c3f400f1000c0f03003fc4f0fd
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ffe3c00cf0fff0008303e0fff4fffdffff433fe
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 2) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 2) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 16877901217
noncomputable def c264tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2be2035eab40001af569500015cd5a5400280d7aad0000000ca040005ead281000000006000558006ba07c56001af2000066ad281
noncomputable def c264tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x57d735cc58be39ae6af40579af5cc57c5e6bd7314002e6b9abd000b7ae6af4af8deb9abd8be37ae6af4af8e6b9abd
noncomputable def c264tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2403169303213) c264tll c264tlr
noncomputable def c264trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22f89af57e62be2001977a2f880065de2be26bd5f980029af57b62ad00000c0a2b90000302000a0001638002d7357b6
noncomputable def c264trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f17e6b98d7015f7ae635df17deb98d7015f9ae635c05780d78d78be35cd5f9805580004037c56000246df1780d78d7
noncomputable def c264tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753992423398) c264trl c264trr
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136703458501) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19ae6f5c80d7ae6a6bd40030000), (unpackWindows 8 3 5 0x8be257c5f1780af7c5602ac0028000), c264t⟩
theorem c264tll_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tll.values = true := by
  decide +kernel
theorem c264tlr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tlr.values = true := by
  decide +kernel
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2403169303213) c264tll c264tlr (by decide +kernel) c264tll_closed c264tlr_closed
theorem c264trl_closed : every (GhostNGram.checkLocal c264M c264S 2) c264trl.values = true := by
  decide +kernel
theorem c264trr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264trr.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753992423398) c264trl c264trr (by decide +kernel) c264trl_closed c264trr_closed
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 2) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136703458501) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 5357909217
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf000830fdcc3f40002003c700f1000c300303c0c0c0f1
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cf3c00cc00f0c33cc3fecc0f803fec0ffb0003
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30ccc00), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 2) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 2) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 11757909217
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0bc3020f3f7c002f3008f330003c40c30000c0f0303f0c030fd
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cfc033cc0c030f00ff8f003f3308303e0f0f80c03
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 16877909217
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0fbf0fdf0008303e003c430fd000c0f030fc0c0f0fd
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc00c30ff3c3fff3fe00ff833fe3cff8f003
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 2) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 2) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 18157909217
noncomputable def c268tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffbf0fdf0008303e003c430fd000c0f030fc0c0f0fd
noncomputable def c268tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc0fc30ff3c3fff0033cffbf3fe3c00cf03f
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c268t⟩
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tl.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tr.values = true := by
  decide +kernel
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 23277909217
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff0c0f803fe3c00c30fd000c0f030003c7c002
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 2) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 24557909217
noncomputable def c270t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff00ffc03fe3c00c0fc30c3f7c002000c0f030003c4303e
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c270t⟩
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 2) c270t.values = true := by
  decide +kernel
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 10477917217
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c002003c430fd0f3f4fc30000c0f030030c0ff30
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf3c00cfc033fc0c303e03c0bcf02f0f083c3e
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248834) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 2) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 2) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248834) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 15597917217
noncomputable def c272t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc303e3c00c30fd000c0f030003c7c002
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c272t⟩
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 2) c272t.values = true := by
  decide +kernel
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 23277917217
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfbc00203f08303e003c40cf1000c0f03003cc030fd
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffff30ff00fff33ff3cf0cffc3f0ffbcffe3c00f303f
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0x3c3f00), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 237973237
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c31f0c4c0c00c30300033c0c
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3ef0fb002f3c4c0df037c02
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 237973257
noncomputable def c275tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0c0c3330c303000cc033c0c3cc0330ccc0c3000c3030f0c3f30
noncomputable def c275tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3700d33c40f1c3c7cf13cc4331ccc4c3100c7031f0c7f31
noncomputable def c275tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c275tll c275tlr
noncomputable def c275trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f02cc08f02300bccdc00bc02c337f0d033730df03430d3c34ccd
noncomputable def c275trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33c0cc03f00ff033cfbc3eccfb03e330bcc230fbf3e
noncomputable def c275tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c275trl c275trr
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c275t⟩
theorem c275tll_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tll.values = true := by
  decide +kernel
theorem c275tlr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tlr.values = true := by
  decide +kernel
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c275tll c275tlr (by decide +kernel) c275tll_closed c275tlr_closed
theorem c275trl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trl.values = true := by
  decide +kernel
theorem c275trr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275trr.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c275trl c275trr (by decide +kernel) c275trl_closed c275trr_closed
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 237973277
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4c31f0c7c0c00c000c3030031
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0230fb0023037c0d0008c02
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 237973297
noncomputable def c277tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccc0f30fcc3c3000c303030c0330
noncomputable def c277tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c7f0c00c730c3033c0c0c30f0c
noncomputable def c277tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c277tlll c277tllr
noncomputable def c277tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4f31f0c4331ccc7f31
noncomputable def c277tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3730d3c37c0d003700d303430d
noncomputable def c277tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c277tlrl c277tlrr
noncomputable def c277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c277tll c277tlr
noncomputable def c277trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc08c02f008002c334ccdf337002
noncomputable def c277trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fbcc200fb0c23c0bf020308cc2
noncomputable def c277trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c277trll c277trlr
noncomputable def c277trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c003c00cf3ef0f833eccfbf3e
noncomputable def c277trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30f0c3330ff030c0f3033c0c0c3
noncomputable def c277trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c277trrl c277trrr
noncomputable def c277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c277trl c277trr
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c277t⟩
theorem c277tlll_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tlll.values = true := by
  decide +kernel
theorem c277tllr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tllr.values = true := by
  decide +kernel
theorem c277tll_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c277tlll c277tllr (by decide +kernel) c277tlll_closed c277tllr_closed
theorem c277tlrl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tlrl.values = true := by
  decide +kernel
theorem c277tlrr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tlrr.values = true := by
  decide +kernel
theorem c277tlr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c277tlrl c277tlrr (by decide +kernel) c277tlrl_closed c277tlrr_closed
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c277tll c277tlr (by decide +kernel) c277tll_closed c277tlr_closed
theorem c277trll_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trll.values = true := by
  decide +kernel
theorem c277trlr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trlr.values = true := by
  decide +kernel
theorem c277trl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c277trll c277trlr (by decide +kernel) c277trll_closed c277trlr_closed
theorem c277trrl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trrl.values = true := by
  decide +kernel
theorem c277trrr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trrr.values = true := by
  decide +kernel
theorem c277trr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c277trrl c277trrr (by decide +kernel) c277trrl_closed c277trrr_closed
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c277trl c277trr (by decide +kernel) c277trl_closed c277trr_closed
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 237973337
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef00f0023037c0df008c31f0c4c0c00c000cf0300f1
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 237973357
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fc0230fb0023037c0d30080f130c7c31f0300300030c0c00c400d
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 237973377
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037c3103c400df03003100c000c3030c31
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0330fbc3e300fc02000b002300803e
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 237973457
noncomputable def c281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef00f0023037c0df008c31f0c4c3c00c003cf0f00f1
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c281t⟩
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  decide +kernel
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 237973477
noncomputable def c282t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f008c3ec008c0df034c0203c4c31f0c4c3c00c003cf0f000d
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c282t⟩
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  decide +kernel
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 237973497
noncomputable def c283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300fc03f00bc0dc008c3e03c4c31f0c4c3c00c003cf0f0c0d
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c283t⟩
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  decide +kernel
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 237973557
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cccf303c30f3c3c3cc3f3000c0330ccc003c
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df0370f133c7cf13cc7f31fcf0c31f0c40f1
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c284tll c284tlr
noncomputable def c284trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c2f30bc02cc0bf023337ccdfc340cdc337002
noncomputable def c284trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30fc033c0ff033cfbf3e30fbc3eccf8c03
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trl.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trr.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 238053237
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4cccf3300cc00c000cc0330cc
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0230fbc3d03c70f130f7002
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 238053277
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4ccc00c00ccc333ccc
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3e300c03ef0f7002f00b03e
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 238053337
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33df0008f03d3ccc400f13f0f43ccc3c0c4030c000c00c300c330fc31
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc033cc0c3c3eff308303e3c00fc0c2fc30bc302f300bfc02fcc0bccc2
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0xf0c0), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 2) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 2) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 238053437
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f002f008c3ef0f4cfdf0c40f130f7cfd
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 238053457
noncomputable def c289t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef00f00230f7c3df008c31f0c4cfc00c00fcf3f00f1
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c289t⟩
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  decide +kernel
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 238053477
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0fbc03f00bc3dc008c3e03c4c31f0c4cfc00c00fcf3f0c3d
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 1518069217
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d33c7cf130f7c3100c303030c40f1
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3fbc03303c0fef008c3ef0f8cfe
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 238613257
noncomputable def c292tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330c30c33c30c00c30f330fccc3030c0ccc0c330f0cc00330000c33030c0cc33330
noncomputable def c292tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f3c7fcf10f3c4ccf1f33c73cf1033c4c0f1f03c400f13cc33f30cc03c70cf1
noncomputable def c292tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c292tll c292tlr
noncomputable def c292trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00f8303ef00cbfccd300c8c03ecf337cccd0f3370ccdf03340ccd33334fccd
noncomputable def c292trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f30ffcc3fc30f30c33c30f3cc3cc00cf33efccf8333e30cfbc33ecccf8f003
noncomputable def c292tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c292trl c292trr
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c292t⟩
theorem c292tll_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tll.values = true := by
  decide +kernel
theorem c292tlr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tlr.values = true := by
  decide +kernel
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c292tll c292tlr (by decide +kernel) c292tll_closed c292tlr_closed
theorem c292trl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trl.values = true := by
  decide +kernel
theorem c292trr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292trr.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c292trl c292trr (by decide +kernel) c292trl_closed c292trr_closed
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 238613277
noncomputable def c293tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf0c33030c30c33300cfccc0300c00c333330f0cc03330c0cc00030cc0c0033030cc0f330
noncomputable def c293tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3334c0cdf0334fcf10f3c73cf1ff3c4ccf1033c70cf1003c7330c3cc33f30cc03c7ccf1
noncomputable def c293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c293tll c293tlr
noncomputable def c293trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33cb0cf2333cbc0f2c03c8c0f2033cbc032ff334c032cf334cccdf33343ccd3f33400f2
noncomputable def c293trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff30f3cc33f30cf0c33c00f30c3fc30ff33ecccf8f33ef0cfbc03e0c0f8c33e0ccfb3003
noncomputable def c293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c293trl c293trr
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199885) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c293t⟩
theorem c293tll_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tll.values = true := by
  decide +kernel
theorem c293tlr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tlr.values = true := by
  decide +kernel
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c293tll c293tlr (by decide +kernel) c293tll_closed c293tlr_closed
theorem c293trl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293trl.values = true := by
  decide +kernel
theorem c293trr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293trr.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c293trl c293trr (by decide +kernel) c293trl_closed c293trr_closed
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199885) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 238613297
noncomputable def c294tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf330f0cc03330cccc30330000c3303000cc0c330
noncomputable def c294tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc33330c3cc33c30c00c33030c30c30330c
noncomputable def c294tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c294tlll c294tllr
noncomputable def c294tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c43cf1cf3c4ccf1c03c40cf1c33c7ccf1
noncomputable def c294tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf337cccd0f3370ccd30337c0cd03334cccd
noncomputable def c294tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c294tlrl c294tlrr
noncomputable def c294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c294tll c294tlr
noncomputable def c294trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f8c03ef00f8003eff334c032f00cb003e
noncomputable def c294trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc00cf33efccf8333ec0cf8c33ef0cfb333e
noncomputable def c294trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c294trll c294trlr
noncomputable def c294trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c30c30c3cc30cc0c33c00c00c3c030fc0c3
noncomputable def c294trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff30f3cc33f30fccc30330f0cc33330c3cc3
noncomputable def c294trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258243) c294trrl c294trrr
noncomputable def c294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c294trl c294trr
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c294t⟩
theorem c294tlll_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tlll.values = true := by
  decide +kernel
theorem c294tllr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tllr.values = true := by
  decide +kernel
theorem c294tll_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c294tlll c294tllr (by decide +kernel) c294tlll_closed c294tllr_closed
theorem c294tlrl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tlrl.values = true := by
  decide +kernel
theorem c294tlrr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tlrr.values = true := by
  decide +kernel
theorem c294tlr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c294tlrl c294tlrr (by decide +kernel) c294tlrl_closed c294tlrr_closed
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c294tll c294tlr (by decide +kernel) c294tll_closed c294tlr_closed
theorem c294trll_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trll.values = true := by
  decide +kernel
theorem c294trlr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trlr.values = true := by
  decide +kernel
theorem c294trl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c294trll c294trlr (by decide +kernel) c294trll_closed c294trlr_closed
theorem c294trrl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trrl.values = true := by
  decide +kernel
theorem c294trrr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trrr.values = true := by
  decide +kernel
theorem c294trr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258243) c294trrl c294trrr (by decide +kernel) c294trrl_closed c294trrr_closed
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c294trl c294trr (by decide +kernel) c294trl_closed c294trr_closed
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 238613337
noncomputable def c295tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c33cf03ccc33f303fcc33c303f0c0f030000c33030030c33330
noncomputable def c295tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f0ccc333c30cccc33cf0cf30333c0ccffc3c00ccc030030c
noncomputable def c295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c295tll c295tlr
noncomputable def c295trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c032f30c83ccdf0f37cfcdf033430cdccf333fcc003c7cccd
noncomputable def c295trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3033fc0c3c3e3c00cfc03f0fcbcff2f3ccbc0f2f33c8303e
noncomputable def c295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246578) c295trl c295trr
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212172) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3f00), c295t⟩
theorem c295tll_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tll.values = true := by
  decide +kernel
theorem c295tlr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tlr.values = true := by
  decide +kernel
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c295tll c295tlr (by decide +kernel) c295tll_closed c295tlr_closed
theorem c295trl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295trl.values = true := by
  decide +kernel
theorem c295trr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295trr.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246578) c295trl c295trr (by decide +kernel) c295trl_closed c295trr_closed
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212172) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 238613357
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c4fff000c300f0c3c3c0fcf0000c330303ccc0f3f0
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0030ccc83f320c0f83fcdf03343ccd0cf37c032
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0x3c3f00), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 238613377
noncomputable def c297tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c30330ccc030030c30c3333303ccc00330000c330300ccc3f330
noncomputable def c297tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfccd300cbcccd0f3373ccdf03340ccd003c40cf130334cccd
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c297tll c297tlr
noncomputable def c297trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3e330f8c03ef00f8303e3f0c8c0f2030c83c32cf0c8ccf2
noncomputable def c297trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cc33f30f3303cc30cf0c3cc00cf00330cfbc33e0ccf83303
noncomputable def c297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248894) c297trl c297trr
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245810) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c297t⟩
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tll.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tlr.values = true := by
  decide +kernel
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297trl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297trl.values = true := by
  decide +kernel
theorem c297trr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297trr.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248894) c297trl c297trr (by decide +kernel) c297trl_closed c297trr_closed
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245810) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 238613457
noncomputable def c298tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3333c3ccf3c33c00cf0c33c0ccf333303ccc00330000c330300ccc3f330
noncomputable def c298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0cd03337fcf1cf3c4fcf130337f0f1033c730f1003c430f13c3c43cf1
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c298tll c298tlr
noncomputable def c298trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03e30cf8303e300fbc03e3c0fbfccd300cb3ccdf33343ccd3f337c032
noncomputable def c298trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f30ffcc33c30ff0c3cf30cf003fc00ff33e0ccf8f33ecc00f30c3
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246590) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c298t⟩
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tll.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tlr.values = true := by
  decide +kernel
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trl.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trr.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246590) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 238613477
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0334f0cdfccf0333c3ccf000f1fc0f3f3303c0f3f030000c330303ccc0033c
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303e3c00cfcf2fc3c83cf2ff3cbf0320c3cbfccd0f334fccdf00c8f0f2
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 2) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 2) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 238613497
noncomputable def c300tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf0f33000cf03330000c3303000cc33330
noncomputable def c300tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf334cccdf3337c0cd003c40cf1303340ccd
noncomputable def c300tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246588) c300tll c300tlr
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f30c3cc3cf30f30c33c00c30c33c30c333e30cfbc33ef00f8c032f00c8c03e0c0fb3003
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c300t⟩
theorem c300tll_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tll.values = true := by
  decide +kernel
theorem c300tlr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tlr.values = true := by
  decide +kernel
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246588) c300tll c300tlr (by decide +kernel) c300tll_closed c300tlr_closed
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 2) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 238613557
noncomputable def c301tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c33c0ccf3f33000cf0c33c0ccc33330000c3303000cc0f330
noncomputable def c301tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cd03334fcf1ff3c4c0cd033c43cf13ccf3f33c003c73cf1
noncomputable def c301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209724) c301tll c301tlr
noncomputable def c301trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e30cfbc032300fbc03e3f337fccdf33343ccdcf334c032
noncomputable def c301trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcc3ff30cf0c3fc30f3cc3cc00cf0030ccf8f33efccfb30c3
noncomputable def c301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246590) c301trl c301trr
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c301t⟩
theorem c301tll_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tll.values = true := by
  decide +kernel
theorem c301tlr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tlr.values = true := by
  decide +kernel
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209724) c301tll c301tlr (by decide +kernel) c301tll_closed c301tlr_closed
theorem c301trl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trl.values = true := by
  decide +kernel
theorem c301trr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trr.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246590) c301trl c301trr (by decide +kernel) c301trl_closed c301trr_closed
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 238613597
noncomputable def c302tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33c3ccc0033c30cf03330000c3303000cc33330
noncomputable def c302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf337cccd0f3340ccd033c4c0cdf0334cccd
noncomputable def c302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c302tll c302tlr
noncomputable def c302trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf8c33ef0cf8303ef00c8c03ef00f8033e
noncomputable def c302trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f30c3cc3cf30cf0c33c00c30c3cc30c0cc3
noncomputable def c302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c302trl c302trr
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30fc300), c302t⟩
theorem c302tll_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tll.values = true := by
  decide +kernel
theorem c302tlr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tlr.values = true := by
  decide +kernel
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c302tll c302tlr (by decide +kernel) c302tll_closed c302tlr_closed
theorem c302trl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trl.values = true := by
  decide +kernel
theorem c302trr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trr.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c302trl c302trr (by decide +kernel) c302trl_closed c302trr_closed
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 238621237
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4f31fcc40f1f03033100c303030c3331
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f3c8c3ef0fb032f3c40cdc334cf2
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 238621257
noncomputable def c304tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16b39ce76005ada139d8016a39ce76005ac2739d86eea0001432afa80039d80000000060145380001806a0e000060005a80739d8
noncomputable def c304tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa8a000ec740004276815000139da0540005a1881500013b40a040004310281016b3b4278375500002810000000ca077550076815
noncomputable def c304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24363469280) c304tll c304tlr
noncomputable def c304trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb39ced54002da13b55000a39ced54002c273b556eea39da0f4addced0b55015a01db685bba8ed07a9000b0b430d77578073b55
noncomputable def c304trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15a000100c002ce76ac2000b6862b08add8003adadd5e01dab080028e76ac2aa8a0000e08ad40000382000a0001a38002c276ac2
noncomputable def c304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23314131053) c304trl c304trr
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744103099165) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1686273b42761ced685803b4e7384e639ced0980739da10b400018000), (unpackWindows 9 3 5 0x15bb6eebbabc056eeaa2b5155140028000), c304t⟩
theorem c304tll_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tll.values = true := by
  decide +kernel
theorem c304tlr_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tlr.values = true := by
  decide +kernel
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24363469280) c304tll c304tlr (by decide +kernel) c304tll_closed c304tlr_closed
theorem c304trl_closed : every (GhostNGram.checkLocal c304M c304S 2) c304trl.values = true := by
  decide +kernel
theorem c304trr_closed : every (GhostNGram.checkLocal c304M c304S 2) c304trr.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 2) c304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23314131053) c304trl c304trr (by decide +kernel) c304trl_closed c304trr_closed
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 2) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744103099165) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 238621277
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fcf230fb03203370cd33c80f13cc7f310cc403030c3c0cccc70f1
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 238621297
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13cc7f3103c433100c0c30f033331
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3ec00ccf2c334032c0cbcf2
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 238621337
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f8f003f00c800f1f0337f0f23ccc4f00cfc030000c000c330300c033f331
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3f00), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 2) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 238621377
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc433100c0c30f033331
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3ef0f8cf203370cdc0cbcf2
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 238621457
noncomputable def c309tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16a3b4278005ac2739d8016b39ce761bba800058c0000000060165380001806a0e000060005ada139d8
noncomputable def c309tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x168620540004276815000139da0540004310281dd560000a04000000328100013b40a077558076815
noncomputable def c309tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24355080672) c309tll c309tlr
noncomputable def c309trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb39ced54002da13b55000b09ced54002bad0c352b50000ec740568076da16eea3b41cb4addda0eb55
noncomputable def c309trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15a000100c002da18ac22b76000eb68002c276ac2aaca0000e08ad40000382000a0001a38002ce76ac2
noncomputable def c309tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23288703085) c309trl c309trr
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2934133766941) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5a189ced09da0eb00769ce709ced09bad01da168380018000), (unpackWindows 8 3 5 0x2b76ddd4056eeab2b5155940028000), c309t⟩
theorem c309tll_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tll.values = true := by
  decide +kernel
theorem c309tlr_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tlr.values = true := by
  decide +kernel
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24355080672) c309tll c309tlr (by decide +kernel) c309tll_closed c309tlr_closed
theorem c309trl_closed : every (GhostNGram.checkLocal c309M c309S 2) c309trl.values = true := by
  decide +kernel
theorem c309trr_closed : every (GhostNGram.checkLocal c309M c309S 2) c309trr.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23288703085) c309trl c309trr (by decide +kernel) c309trl_closed c309trr_closed
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 2) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2934133766941) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 238621477
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xdd56000ec740005a188152b50000ec74000427681500013b40a040004310281000139da05405abad09e0016b09ce76005ace739d86eea000163000000001806a0e0000602ab38000180016b684e7600000003281
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x568000403000b6862b08add8003ada000b09dab0b7558000382000a0001a38002ce76ac2015b675a1b4002c273b55000b39ced54add8eceb556eea01d9cb4002bad0c35000b684ed54ad40000382
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23220153761) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb43139da13b59d600ed39ce139da1375a03b380018000), (unpackWindows 7 3 5 0x56edbba80addd5656a00028000), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23220153761) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 238621497
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fcf230fb03203370cd33c80f13cc7f310cc403030c3c3cccc70f1
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 1518629217
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00c8f332f0334f3cdfcf3400f10c3c73030000c0c030fc3c330f1
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf0f300f3c00ff0033cf0cff3effcf83f3e0c0f8f03ecfcfbc0fe
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 2) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 2) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 2798629217
noncomputable def c313tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ff0c0c40f133c3cf000c0c30f0c0ff0
noncomputable def c313tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8fcdff37032f3343cd03370cd33373cd
noncomputable def c313tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c313tll c313tlr
noncomputable def c313trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf833eccf8f3efccb03e0ccb3323cc8c3e
noncomputable def c313trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ffc3303cccf330fcc3cff8c03f00cfc3
noncomputable def c313tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c313trl c313trr
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c313t⟩
theorem c313tll_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tll.values = true := by
  decide +kernel
theorem c313tlr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tlr.values = true := by
  decide +kernel
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c313tll c313tlr (by decide +kernel) c313tll_closed c313tlr_closed
theorem c313trl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313trl.values = true := by
  decide +kernel
theorem c313trr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313trr.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c313trl c313trr (by decide +kernel) c313trl_closed c313trr_closed
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 4078629217
noncomputable def c314tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdffc00f1c3c7cf000c0c3033c0ff0
noncomputable def c314tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccbfcd0f373cd3f37032
noncomputable def c314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c314tll c314tlr
noncomputable def c314trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcffbf3ec3fb33ec0f8c3e0cf8f3e
noncomputable def c314trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333cfc3f00ccc3f30ffc3
noncomputable def c314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c314trl c314trr
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c314t⟩
theorem c314tll_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tll.values = true := by
  decide +kernel
theorem c314tlr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tlr.values = true := by
  decide +kernel
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c314tll c314tlr (by decide +kernel) c314tll_closed c314tlr_closed
theorem c314trl_closed : every (GhostNGram.checkLocal c314M c314S 1) c314trl.values = true := by
  decide +kernel
theorem c314trr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314trr.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 1) c314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c314trl c314trr (by decide +kernel) c314trl_closed c314trr_closed
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 5358629217
noncomputable def c315tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cd0f340f1c3c40cdf3c0ff000c0c3033c3ff0
noncomputable def c315tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8f32fccb03ec0c83323f37fcd00cb332
noncomputable def c315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c315tll c315tlr
noncomputable def c315trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f003300fc03c3fb3feccf8f3efcf8003
noncomputable def c315trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cccf0f3f3cf303c0cfff0c00fc03f0cf
noncomputable def c315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c315trl c315trr
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c315t⟩
theorem c315tll_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tll.values = true := by
  decide +kernel
theorem c315tlr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tlr.values = true := by
  decide +kernel
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c315tll c315tlr (by decide +kernel) c315tll_closed c315tlr_closed
theorem c315trl_closed : every (GhostNGram.checkLocal c315M c315S 1) c315trl.values = true := by
  decide +kernel
theorem c315trr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315trr.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 1) c315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c315trl c315trr (by decide +kernel) c315trl_closed c315trr_closed
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 9198629217
noncomputable def c316tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf033430cd30037c00d30334f0f0fc3c0f030000c33030fc0c000f1
noncomputable def c316tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3332cccc83032cc0c8f0323cf34c0323c33433cdccf37c032
noncomputable def c316tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c316tll c316tlr
noncomputable def c316trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3cf83f3ecccf80f3e33cf8c33ef0cf8303e300fbc03e00cf8333e
noncomputable def c316trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c3cc03cf0c30cf0f33c33c00c30c3303fbc0fecc00f30c3
noncomputable def c316tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212798) c316trl c316trr
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c316t⟩
theorem c316tll_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tll.values = true := by
  decide +kernel
theorem c316tlr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tlr.values = true := by
  decide +kernel
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c316tll c316tlr (by decide +kernel) c316tll_closed c316tlr_closed
theorem c316trl_closed : every (GhostNGram.checkLocal c316M c316S 2) c316trl.values = true := by
  decide +kernel
theorem c316trr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316trr.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 2) c316tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212798) c316trl c316trr (by decide +kernel) c316trl_closed c316trr_closed
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 2) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 10478629217
noncomputable def c317tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdffc00f1c3c7cf000c0c3033c0ff0
noncomputable def c317tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332cccbfcd0f373cd3f37032
noncomputable def c317tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c317tll c317tlr
noncomputable def c317trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fe3cfbf3ec3f833e00fb03e30fb33e
noncomputable def c317trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333cfc3f00ccc3f30ffc3
noncomputable def c317tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c317trl c317trr
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c317t⟩
theorem c317tll_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tll.values = true := by
  decide +kernel
theorem c317tlr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tlr.values = true := by
  decide +kernel
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c317tll c317tlr (by decide +kernel) c317tll_closed c317tlr_closed
theorem c317trl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317trl.values = true := by
  decide +kernel
theorem c317trr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317trr.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c317trl c317trr (by decide +kernel) c317trl_closed c317trr_closed
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 11758629217
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300f3cf0fc00ff03f8303e0fcf8f003f00cbc0cd3cf37f0f0000c33030003c4f332
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 2) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
