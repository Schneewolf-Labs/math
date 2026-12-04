import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c117M : Machine 4 := unpackMachine4 1206796477
noncomputable def c117tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd5d637735f17abbb99d44015637735f3549800040c000000006010628000180000a0001030002bb99d44
noncomputable def c117tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbaf5ccc6f457aa00039b92af5ccc6f44a8300037159a0c0000a0400000032810001ccc4a066830003715
noncomputable def c117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722359812737) c117tll c117tlr
noncomputable def c117trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd52637658880003b99896000a37658880540000302a4d801bb994002bb9f5e95eaeee7d7a69340000302
noncomputable def c117trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd52637732ce934006ec9b000a37732ceebd006ea7201743773f9b57d0ddcfe62af401ba9c8054006ec9b
noncomputable def c117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1626244487374) c117trl c117trr
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23085903461) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xddc773201b80018000), (unpackWindows 13 3 5 0x5d7a2af4bd5d7aa6a93d5d602ae93400a89a0c54180028000), c117t⟩
theorem c117tll_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tll.values = true := by
  decide +kernel
theorem c117tlr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tlr.values = true := by
  decide +kernel
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722359812737) c117tll c117tlr (by decide +kernel) c117tll_closed c117tlr_closed
theorem c117trl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117trl.values = true := by
  decide +kernel
theorem c117trr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117trr.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1626244487374) c117trl c117trr (by decide +kernel) c117trl_closed c117trr_closed
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 2) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23085903461) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 1209996477
noncomputable def c118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd0c3730d033400d03c70f10fc700d
noncomputable def c118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c118tll c118tlr
noncomputable def c118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f83c2cf08fc2030b0c2cf37002cc08cc2
noncomputable def c118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cc333cccc03303fb0fecffb033
noncomputable def c118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c118trl c118trr
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c118t⟩
theorem c118tll_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tll.values = true := by
  decide +kernel
theorem c118tlr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tlr.values = true := by
  decide +kernel
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c118tll c118tlr (by decide +kernel) c118tll_closed c118tlr_closed
theorem c118trl_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trl.values = true := by
  decide +kernel
theorem c118trr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118trr.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 1) c118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c118trl c118trr (by decide +kernel) c118trl_closed c118trr_closed
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 1) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 1213196477
noncomputable def c119tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x310cc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cdc0080cdc3343cdc03430dc3c43f1003730d
noncomputable def c119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c119tll c119tlr
noncomputable def c119trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe0ffb03eccf80fe0f0b3c2030b0c23308fc2
noncomputable def c119trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcccf30fcf3f30ccf33300cf03330ccf33
noncomputable def c119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c119trl c119trr
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c119t⟩
theorem c119tll_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tll.values = true := by
  decide +kernel
theorem c119tlr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tlr.values = true := by
  decide +kernel
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c119tll c119tlr (by decide +kernel) c119tll_closed c119tlr_closed
theorem c119trl_closed : every (GhostNGram.checkLocal c119M c119S 1) c119trl.values = true := by
  decide +kernel
theorem c119trr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119trr.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 1) c119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c119trl c119trr (by decide +kernel) c119trl_closed c119trr_closed
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 1) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 3776396477
noncomputable def c120tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ccf033330cccc00200f340fcd00ccf00cdc03c400cdc00c400300c0c0300c003c40ccd
noncomputable def c120tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3f3f03cf03f3c3ff3c3fcccff300f3c33f3c0fccc3f30f3cc0cf3c33ccccf300fcc0ff3
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200499) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xccc00), c120t⟩
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tl.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tr.values = true := by
  decide +kernel
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200499) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 8896396477
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a2836464b400000032810000b70ca04a830003615000a0001030002c56e40c000000006010628000180000115b8600a830000281
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15128ca34c0028d915a3000b194568c05432328d30000c8adc5c0004a2b71701500000c08054322ba3a015128ae8e8054006c89b
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724312594733) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x251932328ca236462b7006c9456c8ac0018000), (unpackWindows 4 3 5 0x15054180028000), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 2) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724312594733) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 16576396477
noncomputable def c122tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9e280001434a8300037152a0c0000a0678a00002810000000ca07bd9800ac5c076601bb1731428000180000000006010628000180000a0001033bd9806ec5c
noncomputable def c122tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3bde8dd79e901500000c0bbde81579e9003a375e7a41de8dd79e90762375f4d7bd88dd7d350762055f4d7bd88157d350022375f4d41de81579e9
noncomputable def c122tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2717103699733) c122tll c122tlr
noncomputable def c122trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1debafaec7ef7aebebb1fbdeaafaec70000ebebb1c00ebafaec7000a375da8c00eaafaec7ecf0000e8e80003aed897015001bae6c1deaafaec7
noncomputable def c122trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d98dd76e3ef66375db8fb3c006ebd30766055db8fbd981576e3077aebb633fbdebaed8cf077aabb633fbdeaaed8cf003aebb633fb3c000abd3
noncomputable def c122tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3937327311) c122trl c122trr
noncomputable def c122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4070555257386) c122tl c122tr
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x6eb815700dc00280018000), (unpackWindows 11 3 5 0x1def41de801decf13c53bd983b3015054180028000), c122t⟩
theorem c122tll_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tll.values = true := by
  decide +kernel
theorem c122tlr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tlr.values = true := by
  decide +kernel
theorem c122tl_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2717103699733) c122tll c122tlr (by decide +kernel) c122tll_closed c122tlr_closed
theorem c122trl_closed : every (GhostNGram.checkLocal c122M c122S 2) c122trl.values = true := by
  decide +kernel
theorem c122trr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122trr.values = true := by
  decide +kernel
theorem c122tr_closed : every (GhostNGram.checkLocal c122M c122S 2) c122tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3937327311) c122trl c122trr (by decide +kernel) c122trl_closed c122trr_closed
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 2) c122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4070555257386) c122tl c122tr (by decide +kernel) c122tl_closed c122tr_closed
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 24256396477
noncomputable def c123tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cdc03c400cdc03370031000c030300c03000f1
noncomputable def c123tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33333f080333c0ccc0fc203f370fcd3000b0fc2
noncomputable def c123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c123tll c123tlr
noncomputable def c123trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f30f3cc03f3c0fcf0cf3c3ccccf33033ccccf3
noncomputable def c123trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fff03ff03ffc3ff303fcf0ff333fcc03ff
noncomputable def c123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c123trl c123trr
noncomputable def c123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c123tl c123tr
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xccc00), c123t⟩
theorem c123tll_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tll.values = true := by
  decide +kernel
theorem c123tlr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tlr.values = true := by
  decide +kernel
theorem c123tl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c123tll c123tlr (by decide +kernel) c123tll_closed c123tlr_closed
theorem c123trl_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trl.values = true := by
  decide +kernel
theorem c123trr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123trr.values = true := by
  decide +kernel
theorem c123tr_closed : every (GhostNGram.checkLocal c123M c123S 2) c123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c123trl c123trr (by decide +kernel) c123trl_closed c123trr_closed
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c123tl c123tr (by decide +kernel) c123tl_closed c123tr_closed
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 10269228477
noncomputable def c124t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f303800fc00b0fd0008c02c3c703103c4c0c00c0c3000c40fd
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c124t⟩
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 1) c124t.values = true := by
  decide +kernel
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 23069228477
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303d03c70f100f403100c0c303033031
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3308c0e00fc0c2c3f7002300b0c2
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 1) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 1) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 7741228477
noncomputable def c126tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc3c3300ccc3333000cc30330000c03030cc0c0c330
noncomputable def c126tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f30c0cc33330c3cc30c30c0c030030cc0c33c30c
noncomputable def c126tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258864) c126tlll c126tllr
noncomputable def c126tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3c7ccf10f3c73cf1033c70cf1300c400f1c03c4ccf1
noncomputable def c126tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd30cf400fdc03f4033d000f7003d300f7033d
noncomputable def c126tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c126tlrl c126tlrr
noncomputable def c126tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c126tll c126tlr
noncomputable def c126trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc008fcfdff3f4c002f33f43cfd033f70cfd333f73cfd
noncomputable def c126trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccc2cc3080cc2c330bc0c20030b00c23030830c2
noncomputable def c126trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c126trll c126trlr
noncomputable def c126trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033cf33efccf800cfcc0f8333e0f30b3cc20c0fb333e
noncomputable def c126trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccf0f33f3ccf3f33ccccff033c0ccfc333fcccf
noncomputable def c126trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49359) c126trrl c126trrr
noncomputable def c126tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249026) c126trl c126trr
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c126t⟩
theorem c126tlll_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlll.values = true := by
  decide +kernel
theorem c126tllr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tllr.values = true := by
  decide +kernel
theorem c126tll_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258864) c126tlll c126tllr (by decide +kernel) c126tlll_closed c126tllr_closed
theorem c126tlrl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlrl.values = true := by
  decide +kernel
theorem c126tlrr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlrr.values = true := by
  decide +kernel
theorem c126tlr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c126tlrl c126tlrr (by decide +kernel) c126tlrl_closed c126tlrr_closed
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c126tll c126tlr (by decide +kernel) c126tll_closed c126tlr_closed
theorem c126trll_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trll.values = true := by
  decide +kernel
theorem c126trlr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trlr.values = true := by
  decide +kernel
theorem c126trl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c126trll c126trlr (by decide +kernel) c126trll_closed c126trlr_closed
theorem c126trrl_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trrl.values = true := by
  decide +kernel
theorem c126trrr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trrr.values = true := by
  decide +kernel
theorem c126trr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49359) c126trrl c126trrr (by decide +kernel) c126trrl_closed c126trrr_closed
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 2) c126tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249026) c126trl c126trr (by decide +kernel) c126trl_closed c126trr_closed
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 2) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 9021228477
noncomputable def c127tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3031ffc0c0c00c7cf000c0c3033c0ff0
noncomputable def c127tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f433dccf70f1ccc4f3103c703d
noncomputable def c127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c127tll c127tlr
noncomputable def c127trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cc23f0b0020ff73fd3ff4c02
noncomputable def c127trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3c0cff3f8ffefffb0cf
noncomputable def c127tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c127trl c127trr
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c127t⟩
theorem c127tll_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tll.values = true := by
  decide +kernel
theorem c127tlr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tlr.values = true := by
  decide +kernel
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c127tll c127tlr (by decide +kernel) c127tll_closed c127tlr_closed
theorem c127trl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127trl.values = true := by
  decide +kernel
theorem c127trr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127trr.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c127trl c127trr (by decide +kernel) c127trl_closed c127trr_closed
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 10301228477
noncomputable def c128t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf30f80cfcc0b0020c08f0203f40f1c3c4c0c00c0c3000c70fd
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c128t⟩
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  decide +kernel
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 23101228477
noncomputable def c129t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30f80ffcf0b0020f08fc203f40f1c3c4c0c00c0c3000c70fd
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c129t⟩
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  decide +kernel
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 10291636477
noncomputable def c130tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c0fcf0333c00cf0c33c03cf0cc3c0c0f00c3c000f0000c03030c03c0f0f0
noncomputable def c130tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300f100fc70031cf330fccc003c70ccc33330f0cc0c33330cc033303ccc
noncomputable def c130tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c130tll c130tlr
noncomputable def c130trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00f8c03e3000833fdccff4003ec0ff700fd00ff733f130fc433f1003f4c3fd
noncomputable def c130trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ccf3f33cf0cf0c33f30cf0f33c333ecccf8c33e00cfb033ef0cf8300f
noncomputable def c130tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c130trl c130trr
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0x3f30ccc00), c130t⟩
theorem c130tll_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tll.values = true := by
  decide +kernel
theorem c130tlr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tlr.values = true := by
  decide +kernel
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c130tll c130tlr (by decide +kernel) c130tll_closed c130tlr_closed
theorem c130trl_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trl.values = true := by
  decide +kernel
theorem c130trr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130trr.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 2) c130tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c130trl c130trr (by decide +kernel) c130trl_closed c130trr_closed
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 2) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 20531636477
noncomputable def c131tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff030303f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c131tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7fcc00c40f10f333ccc330cccf330fcc
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c131tll c131tlr
noncomputable def c131trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b3fd3ff7ffd03f70fdcfc4ff1ffc43fd
noncomputable def c131trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0ffb3fec0f80fec3f8c3f
noncomputable def c131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c131trl c131trr
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c131t⟩
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tll.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tlr.values = true := by
  decide +kernel
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131trl_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trl.values = true := by
  decide +kernel
theorem c131trr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131trr.values = true := by
  decide +kernel
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 1) c131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c131trl c131trr (by decide +kernel) c131trl_closed c131trr_closed
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 1) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 23066036477
noncomputable def c132t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f033b0cecc0b0020c08f0203f40f1c3c4c0c00c0c3000c70fd
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c132t⟩
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  decide +kernel
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 23091636477
noncomputable def c133tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330ff0ffc0c0cf3c03f000c0c3033c33f0
noncomputable def c133tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc7fcc0f333cc3f30031
noncomputable def c133tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c133tll c133tlr
noncomputable def c133trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbffdc00b03e0ff73fdffc40fdc3f4ffd
noncomputable def c133trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3fffffe0ffb3fe3ff8c3f
noncomputable def c133tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c133trl c133trr
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c133t⟩
theorem c133tll_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tll.values = true := by
  decide +kernel
theorem c133tlr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tlr.values = true := by
  decide +kernel
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c133tll c133tlr (by decide +kernel) c133tll_closed c133tlr_closed
theorem c133trl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133trl.values = true := by
  decide +kernel
theorem c133trr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133trr.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c133trl c133trr (by decide +kernel) c133trl_closed c133trr_closed
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 23094836477
noncomputable def c134tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c403103c70f1f030ccc00c0c303033ccc
noncomputable def c134tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ff03e03fb0fe03f70fdcfc4ff1ffc7002
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c134t⟩
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tl.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 1) c134tr.values = true := by
  decide +kernel
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 1) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 23098036477
noncomputable def c135t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f03fb0fecf0b0020f08fc203f40f1c3c4c0c00c0c3000c70fd
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c135t⟩
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 1) c135t.values = true := by
  decide +kernel
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 24448436477
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff30fc0ffcf0f0020f0cfc303f40f1c3c4c0c00c0c3000c70fd
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 1) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
noncomputable def c137M : Machine 4 := unpackMachine4 24704436477
noncomputable def c137tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0300f0ccfcc0ff30ffcc0cf30f3cc00f30000c03030c3cc03f30
noncomputable def c137tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33c4ccf1003c700f1033c4ff0cffc303f0c33c33cf0ccfc330031
noncomputable def c137tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200460) c137tlll c137tllr
noncomputable def c137tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f73cfdc33f4ccfdf33f400fdc03f4fcf10f3c73cf1ff3c40cfd
noncomputable def c137tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3c203f0803c2c0f08c3c203ff70ffdff3f403fdc0ff4c002
noncomputable def c137tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c137tlrl c137tlrr
noncomputable def c137tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249073) c137tll c137tlr
noncomputable def c137trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0f0fc3ccf0cf3c3fcf0cc3c3f0f0c03c333f0bcfc2c0f0c33c3
noncomputable def c137trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ffcfcfcff3fffcffffc30c0ff3fc3f3f0c3fc33ff0c3f3f
noncomputable def c137trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53187) c137trll c137trlr
noncomputable def c137trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fffc3ffff3fc03ffc0ffc3cffcf3fcccff033ff0cfff33fcfcff
noncomputable def c137trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffffffffcfff0ffff3fff03fff0fffccffcf3fffcffccfff
noncomputable def c137trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13311) c137trrl c137trrr
noncomputable def c137tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12543) c137trl c137trr
noncomputable def c137t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200642) c137tl c137tr
noncomputable def c137S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c137t⟩
theorem c137tlll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlll.values = true := by
  decide +kernel
theorem c137tllr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tllr.values = true := by
  decide +kernel
theorem c137tll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200460) c137tlll c137tllr (by decide +kernel) c137tlll_closed c137tllr_closed
theorem c137tlrl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlrl.values = true := by
  decide +kernel
theorem c137tlrr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlrr.values = true := by
  decide +kernel
theorem c137tlr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c137tlrl c137tlrr (by decide +kernel) c137tlrl_closed c137tlrr_closed
theorem c137tl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249073) c137tll c137tlr (by decide +kernel) c137tll_closed c137tlr_closed
theorem c137trll_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trll.values = true := by
  decide +kernel
theorem c137trlr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trlr.values = true := by
  decide +kernel
theorem c137trl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53187) c137trll c137trlr (by decide +kernel) c137trll_closed c137trlr_closed
theorem c137trrl_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trrl.values = true := by
  decide +kernel
theorem c137trrr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trrr.values = true := by
  decide +kernel
theorem c137trr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13311) c137trrl c137trrr (by decide +kernel) c137trrl_closed c137trrr_closed
theorem c137tr_closed : every (GhostNGram.checkLocal c137M c137S 2) c137tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12543) c137trl c137trr (by decide +kernel) c137trl_closed c137trr_closed
theorem c137t_closed : every (GhostNGram.checkLocal c137M c137S 2) c137t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200642) c137tl c137tr (by decide +kernel) c137tl_closed c137tr_closed
noncomputable def c137 : VerifiedNonhalting4 := ⟨c137M,
  GhostNGram.check_neverHalts c137M c137S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c137t_closed)⟩
noncomputable def c138M : Machine 4 := unpackMachine4 25088436477
noncomputable def c138tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffdc00bcfdc3f4cfd3ff40f1c3c4c0c00c0c3000c40fd
noncomputable def c138tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffc3f03ffff3cfccff330ff0ff
noncomputable def c138t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c138tl c138tr
noncomputable def c138S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c138t⟩
theorem c138tl_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tl.values = true := by
  decide +kernel
theorem c138tr_closed : every (GhostNGram.checkLocal c138M c138S 1) c138tr.values = true := by
  decide +kernel
theorem c138t_closed : every (GhostNGram.checkLocal c138M c138S 1) c138t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c138tl c138tr (by decide +kernel) c138tl_closed c138tr_closed
noncomputable def c138 : VerifiedNonhalting4 := ⟨c138M,
  GhostNGram.check_neverHalts c138M c138S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c138t_closed)⟩
noncomputable def c139M : Machine 4 := unpackMachine4 1293252477
noncomputable def c139tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1fcf3333cc3cf3300310c030c3f0f0fc003f0000c03030c0fc033cc
noncomputable def c139tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0cec003cc002003f700fd3033b3ff13ffc7cff1c3fc4cff10ffc7fff1
noncomputable def c139t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c139tl c139tr
noncomputable def c139S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c139t⟩
theorem c139tl_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tl.values = true := by
  decide +kernel
theorem c139tr_closed : every (GhostNGram.checkLocal c139M c139S 2) c139tr.values = true := by
  decide +kernel
theorem c139t_closed : every (GhostNGram.checkLocal c139M c139S 2) c139t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c139tl c139tr (by decide +kernel) c139tl_closed c139tr_closed
noncomputable def c139 : VerifiedNonhalting4 := ⟨c139M,
  GhostNGram.check_neverHalts c139M c139S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c139t_closed)⟩
noncomputable def c140M : Machine 4 := unpackMachine4 2573252477
noncomputable def c140tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00c400f1fcf3333cc3cf3000310c030c3f0f0fc003f0000c03030c0fc033cc
noncomputable def c140tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf033b000f3000800fdc03f4c0ce3ffc43ff1cffc4cff103fc70ff1f3fc7fff1
noncomputable def c140t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c140tl c140tr
noncomputable def c140S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c140t⟩
theorem c140tl_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tl.values = true := by
  decide +kernel
theorem c140tr_closed : every (GhostNGram.checkLocal c140M c140S 2) c140tr.values = true := by
  decide +kernel
theorem c140t_closed : every (GhostNGram.checkLocal c140M c140S 2) c140t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c140tl c140tr (by decide +kernel) c140tl_closed c140tr_closed
noncomputable def c140 : VerifiedNonhalting4 := ⟨c140M,
  GhostNGram.check_neverHalts c140M c140S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c140t_closed)⟩
noncomputable def c141M : Machine 4 := unpackMachine4 3853252477
noncomputable def c141tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f1c00c400f1fcf3333cc3cf3000310c030c3f0f0fc003f0000c03030c0fc033cc
noncomputable def c141tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf033b000f3000b00fd00008c0cefffc73ff13ffc7cff1c3fc4cff10ffc400fd
noncomputable def c141t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c141tl c141tr
noncomputable def c141S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c141t⟩
theorem c141tl_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tl.values = true := by
  decide +kernel
theorem c141tr_closed : every (GhostNGram.checkLocal c141M c141S 2) c141tr.values = true := by
  decide +kernel
theorem c141t_closed : every (GhostNGram.checkLocal c141M c141S 2) c141t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c141tl c141tr (by decide +kernel) c141tl_closed c141tr_closed
noncomputable def c141 : VerifiedNonhalting4 := ⟨c141M,
  GhostNGram.check_neverHalts c141M c141S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c141t_closed)⟩
noncomputable def c142M : Machine 4 := unpackMachine4 7693252477
noncomputable def c142tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cc0fc0c3f0f0fc03030000c0c030f00c003f0
noncomputable def c142tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c70031003c4f3ccfc03033ccccf33f3cc
noncomputable def c142tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c142tll c142tlr
noncomputable def c142trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff133fc7cff10ffc40ff1cc3c4f0f1fc3c70ff1
noncomputable def c142trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc003cc0cef0338c002fffc400fdc03f7c002
noncomputable def c142tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c142trl c142trr
noncomputable def c142t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c142tl c142tr
noncomputable def c142S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c142t⟩
theorem c142tll_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tll.values = true := by
  decide +kernel
theorem c142tlr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tlr.values = true := by
  decide +kernel
theorem c142tl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c142tll c142tlr (by decide +kernel) c142tll_closed c142tlr_closed
theorem c142trl_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trl.values = true := by
  decide +kernel
theorem c142trr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142trr.values = true := by
  decide +kernel
theorem c142tr_closed : every (GhostNGram.checkLocal c142M c142S 2) c142tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c142trl c142trr (by decide +kernel) c142trl_closed c142trr_closed
theorem c142t_closed : every (GhostNGram.checkLocal c142M c142S 2) c142t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c142tl c142tr (by decide +kernel) c142tl_closed c142tr_closed
noncomputable def c142 : VerifiedNonhalting4 := ⟨c142M,
  GhostNGram.check_neverHalts c142M c142S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c142t_closed)⟩
noncomputable def c143M : Machine 4 := unpackMachine4 8973252477
noncomputable def c143tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f0ccfc303f030fc3c3f00c3c330f0000c03030cc0c003f0
noncomputable def c143tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0333ff03ffc3fff033fc3cff0fcfc00ff0c3fc03ff0
noncomputable def c143tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c143tlll c143tllr
noncomputable def c143tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff33cfcc0ff333fcc03f330fccccf30f3ccfcf30cfcc
noncomputable def c143tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc7c33103cc70f3100cc70331c00c4c031f00c4c331
noncomputable def c143tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262092) c143tlrl c143tlrr
noncomputable def c143tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c143tll c143tlr
noncomputable def c143trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff1003f43ff1cffc4fff1c3fc4cff1003c700f103fc7cff1
noncomputable def c143trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3ff40ffdc3ff4cffdc0ff4c3fd303f7c0fd00ff7c3fd
noncomputable def c143trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c143trll c143trlr
noncomputable def c143trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0f3803cec0f38c3ce30008c0cecfff4fffdffff7c0ce
noncomputable def c143trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f3c03cfc0f3c0fcfc003c00cfc3f38cfcef3f3b00cf
noncomputable def c143trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c143trrl c143trrr
noncomputable def c143tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c143trl c143trr
noncomputable def c143t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249649) c143tl c143tr
noncomputable def c143S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c143t⟩
theorem c143tlll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlll.values = true := by
  decide +kernel
theorem c143tllr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tllr.values = true := by
  decide +kernel
theorem c143tll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c143tlll c143tllr (by decide +kernel) c143tlll_closed c143tllr_closed
theorem c143tlrl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlrl.values = true := by
  decide +kernel
theorem c143tlrr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlrr.values = true := by
  decide +kernel
theorem c143tlr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262092) c143tlrl c143tlrr (by decide +kernel) c143tlrl_closed c143tlrr_closed
theorem c143tl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c143tll c143tlr (by decide +kernel) c143tll_closed c143tlr_closed
theorem c143trll_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trll.values = true := by
  decide +kernel
theorem c143trlr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trlr.values = true := by
  decide +kernel
theorem c143trl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c143trll c143trlr (by decide +kernel) c143trll_closed c143trlr_closed
theorem c143trrl_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trrl.values = true := by
  decide +kernel
theorem c143trrr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trrr.values = true := by
  decide +kernel
theorem c143trr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c143trrl c143trrr (by decide +kernel) c143trrl_closed c143trrr_closed
theorem c143tr_closed : every (GhostNGram.checkLocal c143M c143S 2) c143tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c143trl c143trr (by decide +kernel) c143trl_closed c143trr_closed
theorem c143t_closed : every (GhostNGram.checkLocal c143M c143S 2) c143t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249649) c143tl c143tr (by decide +kernel) c143tl_closed c143tr_closed
noncomputable def c143 : VerifiedNonhalting4 := ⟨c143M,
  GhostNGram.check_neverHalts c143M c143S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c143t_closed)⟩
noncomputable def c144M : Machine 4 := unpackMachine4 10253252477
noncomputable def c144tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1fcf3333cc3cf3300310c030c3f0f0fc003f0000c03030c0fc033cc
noncomputable def c144tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf033b000ff000b00fd30008c0cefffc73ff13ffc7cff1c3fc4cff10ffc400fd
noncomputable def c144t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c144tl c144tr
noncomputable def c144S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c144t⟩
theorem c144tl_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tl.values = true := by
  decide +kernel
theorem c144tr_closed : every (GhostNGram.checkLocal c144M c144S 2) c144tr.values = true := by
  decide +kernel
theorem c144t_closed : every (GhostNGram.checkLocal c144M c144S 2) c144t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c144tl c144tr (by decide +kernel) c144tl_closed c144tr_closed
noncomputable def c144 : VerifiedNonhalting4 := ⟨c144M,
  GhostNGram.check_neverHalts c144M c144S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c144t_closed)⟩
noncomputable def c145M : Machine 4 := unpackMachine4 14093252477
noncomputable def c145tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1fcf3333cc3cf3300310c030c3f0f0fc003f0000c03030c0fc033cc
noncomputable def c145tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0cec00fcc002003f700fd3033b3ff13ffc7cff1c3fc4cff10ffc7fff1
noncomputable def c145t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c145tl c145tr
noncomputable def c145S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c145t⟩
theorem c145tl_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tl.values = true := by
  decide +kernel
theorem c145tr_closed : every (GhostNGram.checkLocal c145M c145S 2) c145tr.values = true := by
  decide +kernel
theorem c145t_closed : every (GhostNGram.checkLocal c145M c145S 2) c145t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c145tl c145tr (by decide +kernel) c145tl_closed c145tr_closed
noncomputable def c145 : VerifiedNonhalting4 := ⟨c145M,
  GhostNGram.check_neverHalts c145M c145S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c145t_closed)⟩
noncomputable def c146M : Machine 4 := unpackMachine4 15373252477
noncomputable def c146tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30fc3c3f00c03003f0000c030303c0c303f0
noncomputable def c146tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1fcf3300310c0c733cc30f33c3cc0cf30f3cc
noncomputable def c146tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c146tll c146tlr
noncomputable def c146trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfdcffc4fff1fffc7cff103fc70ff133fc43ff1
noncomputable def c146trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003f3033bc0ce000fc00ce0c3f730fd3000b00ce
noncomputable def c146tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c146trl c146trr
noncomputable def c146t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c146tl c146tr
noncomputable def c146S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c146t⟩
theorem c146tll_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tll.values = true := by
  decide +kernel
theorem c146tlr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tlr.values = true := by
  decide +kernel
theorem c146tl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c146tll c146tlr (by decide +kernel) c146tll_closed c146tlr_closed
theorem c146trl_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trl.values = true := by
  decide +kernel
theorem c146trr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146trr.values = true := by
  decide +kernel
theorem c146tr_closed : every (GhostNGram.checkLocal c146M c146S 2) c146tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c146trl c146trr (by decide +kernel) c146trl_closed c146trr_closed
theorem c146t_closed : every (GhostNGram.checkLocal c146M c146S 2) c146t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c146tl c146tr (by decide +kernel) c146tl_closed c146tr_closed
noncomputable def c146 : VerifiedNonhalting4 := ⟨c146M,
  GhostNGram.check_neverHalts c146M c146S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c146t_closed)⟩
noncomputable def c147M : Machine 4 := unpackMachine4 16653252477
noncomputable def c147tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1705deb7ac06b517adeb01105deb7ac05c16f9deb01ad43e77ac04416f9deb00ad45eb7ac05c1601be660054006f998441601be6616628000180000000006010628000180000a0001030ad43e77ac0
noncomputable def c147tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6b5b3bd5a84056d6f56a1015b3bd5a860b30003795000a37cda84ad6cef56a10000000ca04a83000028182cc0000a04ad6deb74542b5af9dd151ad6be774546b5b7add150a830003795
noncomputable def c147tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23220122700) c147tll c147tlr
noncomputable def c147trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x11058df385e5c16000e0f9ad40df385e2b50000e0f910580003025c160000c09105800383e82e15bd6eb60b84ef5bad6a215bd6eb60b80df3bad6b5b5bd5a85a880df3bad6a213bd6eb40540000302
noncomputable def c147trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6a217add75e0b85eb75d76a20f9dd75da88006f5cf82e001bd73e0b83e775d76a20000163d105d6f585e5c175bd6179705cef585e6b513bd6179105cef585e6b515bd617a0b8000058f
noncomputable def c147tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1582038988894) c147trl c147trr
noncomputable def c147t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 744865355425) c147tl c147tr
noncomputable def c147S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbd6ef9deb7acef51be601bc0018000), (unpackWindows 14 3 5 0x20b835106b5a56b4056ae0b4416d6a0ad400a882cc54180028000), c147t⟩
theorem c147tll_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tll.values = true := by
  decide +kernel
theorem c147tlr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tlr.values = true := by
  decide +kernel
theorem c147tl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23220122700) c147tll c147tlr (by decide +kernel) c147tll_closed c147tlr_closed
theorem c147trl_closed : every (GhostNGram.checkLocal c147M c147S 2) c147trl.values = true := by
  decide +kernel
theorem c147trr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147trr.values = true := by
  decide +kernel
theorem c147tr_closed : every (GhostNGram.checkLocal c147M c147S 2) c147tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1582038988894) c147trl c147trr (by decide +kernel) c147trl_closed c147trr_closed
theorem c147t_closed : every (GhostNGram.checkLocal c147M c147S 2) c147t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 744865355425) c147tl c147tr (by decide +kernel) c147tl_closed c147tr_closed
noncomputable def c147 : VerifiedNonhalting4 := ⟨c147M,
  GhostNGram.check_neverHalts c147M c147S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c147t_closed)⟩
noncomputable def c148M : Machine 4 := unpackMachine4 21773252477
noncomputable def c148tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f1c00c400f13cf3033ccccf33f3cc0c030c3f0f0fc003f0000c03030c0fc3300c
noncomputable def c148tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003f3033bc0cec03f7fff1003f4c002cffc7cff10ffc70ff1f03c40ff133fc4fff1
noncomputable def c148t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c148tl c148tr
noncomputable def c148S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c148t⟩
theorem c148tl_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tl.values = true := by
  decide +kernel
theorem c148tr_closed : every (GhostNGram.checkLocal c148M c148S 2) c148tr.values = true := by
  decide +kernel
theorem c148t_closed : every (GhostNGram.checkLocal c148M c148S 2) c148t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c148tl c148tr (by decide +kernel) c148tl_closed c148tr_closed
noncomputable def c148 : VerifiedNonhalting4 := ⟨c148M,
  GhostNGram.check_neverHalts c148M c148S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c148t_closed)⟩
noncomputable def c149M : Machine 4 := unpackMachine4 1325252477
noncomputable def c149tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c70031003c4f3cc0cf3333ccfcf30300c30fc3c3f000fc00030300c03030c0fc0f00c
noncomputable def c149tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc03cc0fef03f8c002003f700fdf0008fff10ffc73ff133fc730f103fc70ff1f3fc7fff1
noncomputable def c149t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c149tl c149tr
noncomputable def c149S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c149t⟩
theorem c149tl_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tl.values = true := by
  decide +kernel
theorem c149tr_closed : every (GhostNGram.checkLocal c149M c149S 2) c149tr.values = true := by
  decide +kernel
theorem c149t_closed : every (GhostNGram.checkLocal c149M c149S 2) c149t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c149tl c149tr (by decide +kernel) c149tl_closed c149tr_closed
noncomputable def c149 : VerifiedNonhalting4 := ⟨c149M,
  GhostNGram.check_neverHalts c149M c149S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c149t_closed)⟩
noncomputable def c150M : Machine 4 := unpackMachine4 2605252477
noncomputable def c150tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc303f030fc3c3f00c3c330f0000c03030cc0c003f0
noncomputable def c150tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0f3fc03ff0cffc30ff03cfc3f3f003fc0cff0
noncomputable def c150tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c150tlll c150tllr
noncomputable def c150tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfcc03f330fcc33f30f3cc0c03033ccccf33f3cc
noncomputable def c150tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff1003c700f103fc70031cff30ffccfff30c031
noncomputable def c150tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c150tlrl c150tlrr
noncomputable def c150tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c150tll c150tlr
noncomputable def c150trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03f400fdc03f4c0fd3ffc7fff1f3fc43ff1cffc4c03d
noncomputable def c150trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ffd33ff7cffd0fff40ffdc0ff4c3fdf0ff70ffd
noncomputable def c150trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c150trll c150trlr
noncomputable def c150trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffec0ff8c3fef0ffbc0feffff4c002303f803fe
noncomputable def c150trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0cf3f33cf0ff3c30cf33ffbcffecc03f30cf
noncomputable def c150trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200702) c150trrl c150trrr
noncomputable def c150tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c150trl c150trr
noncomputable def c150t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c150tl c150tr
noncomputable def c150S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c150t⟩
theorem c150tlll_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tlll.values = true := by
  decide +kernel
theorem c150tllr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tllr.values = true := by
  decide +kernel
theorem c150tll_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c150tlll c150tllr (by decide +kernel) c150tlll_closed c150tllr_closed
theorem c150tlrl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tlrl.values = true := by
  decide +kernel
theorem c150tlrr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tlrr.values = true := by
  decide +kernel
theorem c150tlr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c150tlrl c150tlrr (by decide +kernel) c150tlrl_closed c150tlrr_closed
theorem c150tl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c150tll c150tlr (by decide +kernel) c150tll_closed c150tlr_closed
theorem c150trll_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trll.values = true := by
  decide +kernel
theorem c150trlr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trlr.values = true := by
  decide +kernel
theorem c150trl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c150trll c150trlr (by decide +kernel) c150trll_closed c150trlr_closed
theorem c150trrl_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trrl.values = true := by
  decide +kernel
theorem c150trrr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trrr.values = true := by
  decide +kernel
theorem c150trr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200702) c150trrl c150trrr (by decide +kernel) c150trrl_closed c150trrr_closed
theorem c150tr_closed : every (GhostNGram.checkLocal c150M c150S 2) c150tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c150trl c150trr (by decide +kernel) c150trl_closed c150trr_closed
theorem c150t_closed : every (GhostNGram.checkLocal c150M c150S 2) c150t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c150tl c150tr (by decide +kernel) c150tl_closed c150tr_closed
noncomputable def c150 : VerifiedNonhalting4 := ⟨c150M,
  GhostNGram.check_neverHalts c150M c150S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c150t_closed)⟩
noncomputable def c151M : Machine 4 := unpackMachine4 3885252477
noncomputable def c151tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c700f1fcf3333cc3cf3300310c030c3f0f0fc003f0000c03030c0fc033cc
noncomputable def c151tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0fecc03cc002003f700fd303fb3ff13ffc7cff1c3fc4cff10ffc7fff1
noncomputable def c151t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c151tl c151tr
noncomputable def c151S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c151t⟩
theorem c151tl_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tl.values = true := by
  decide +kernel
theorem c151tr_closed : every (GhostNGram.checkLocal c151M c151S 2) c151tr.values = true := by
  decide +kernel
theorem c151t_closed : every (GhostNGram.checkLocal c151M c151S 2) c151t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c151tl c151tr (by decide +kernel) c151tl_closed c151tr_closed
noncomputable def c151 : VerifiedNonhalting4 := ⟨c151M,
  GhostNGram.check_neverHalts c151M c151S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c151t_closed)⟩
noncomputable def c152M : Machine 4 := unpackMachine4 7725252477
noncomputable def c152tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c40031c00c4f3cc0cf3333ccfcf33c00cf0fc0c00cc0fc000300c0c003f030fc0300c
noncomputable def c152tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300f303fbc0fec000800fdc03f4c0023ffc43ff1cffc4cff103fc70ff1f3fc7fff1
noncomputable def c152t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c152tl c152tr
noncomputable def c152S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c152t⟩
theorem c152tl_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tl.values = true := by
  decide +kernel
theorem c152tr_closed : every (GhostNGram.checkLocal c152M c152S 2) c152tr.values = true := by
  decide +kernel
theorem c152t_closed : every (GhostNGram.checkLocal c152M c152S 2) c152t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c152tl c152tr (by decide +kernel) c152tl_closed c152tr_closed
noncomputable def c152 : VerifiedNonhalting4 := ⟨c152M,
  GhostNGram.check_neverHalts c152M c152S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c152t_closed)⟩
noncomputable def c153M : Machine 4 := unpackMachine4 14125252477
noncomputable def c153tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cc30fc3c3f00c03003f0000c030303c0c303f0
noncomputable def c153tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f1fcf330031003c733cc30f33c3cc0cf30f3cc
noncomputable def c153tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197580) c153tll c153tlr
noncomputable def c153trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fd3ffc7fff1003f43ff1c3fc4cff1f3fc73ff1
noncomputable def c153trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0ffc0fe0c0ff00fecc3f4c002003f8c0fe
noncomputable def c153tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c153trl c153trr
noncomputable def c153t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c153tl c153tr
noncomputable def c153S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c153t⟩
theorem c153tll_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tll.values = true := by
  decide +kernel
theorem c153tlr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tlr.values = true := by
  decide +kernel
theorem c153tl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197580) c153tll c153tlr (by decide +kernel) c153tll_closed c153tlr_closed
theorem c153trl_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trl.values = true := by
  decide +kernel
theorem c153trr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153trr.values = true := by
  decide +kernel
theorem c153tr_closed : every (GhostNGram.checkLocal c153M c153S 2) c153tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c153trl c153trr (by decide +kernel) c153trl_closed c153trr_closed
theorem c153t_closed : every (GhostNGram.checkLocal c153M c153S 2) c153t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c153tl c153tr (by decide +kernel) c153tl_closed c153tr_closed
noncomputable def c153 : VerifiedNonhalting4 := ⟨c153M,
  GhostNGram.check_neverHalts c153M c153S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c153t_closed)⟩
noncomputable def c154M : Machine 4 := unpackMachine4 15405252477
noncomputable def c154tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c4f031003c7f3ccccf30f3ccc00c4300c30fc3c3f000fc000300c0c3f030c0fc033cc
noncomputable def c154tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3303f303fbc0fefc3f700fd3c3f4c002fffc73ff13ffc7cff1c3fc4cff10ffc400fd
noncomputable def c154t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c154tl c154tr
noncomputable def c154S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c154t⟩
theorem c154tl_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tl.values = true := by
  decide +kernel
theorem c154tr_closed : every (GhostNGram.checkLocal c154M c154S 2) c154tr.values = true := by
  decide +kernel
theorem c154t_closed : every (GhostNGram.checkLocal c154M c154S 2) c154t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c154tl c154tr (by decide +kernel) c154tl_closed c154tr_closed
noncomputable def c154 : VerifiedNonhalting4 := ⟨c154M,
  GhostNGram.check_neverHalts c154M c154S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c154t_closed)⟩
noncomputable def c155M : Machine 4 := unpackMachine4 16685252477
noncomputable def c155tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1115be77a445c56f9de911715806f998a45601be660ad43e77a44000a0001030054006f998000000006010628000180598a0000601115806f998
noncomputable def c155tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a0c000de54a8300002818acc0000a0400000032815d28f9de91294a3e77a446a28f9de9122ba3e77a444528f9de910056806f44c
noncomputable def c155tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823335410244) c155tll c155tlr
noncomputable def c155trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2b50000e2f8054000030244560000c097158000302452237ceeb57488df3bad000a37cda85a888df3bad8ae237ceeb69488df3bad
noncomputable def c155trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa52201bd73e2b8800058f452201bd73d748806f5cf5d2837ce37a94a0df38de6a2837ce37a2ba0df38de452837ce379a88800058f
noncomputable def c155tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823269923006) c155trl c155trr
noncomputable def c155t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2384512169877) c155tl c155tr
noncomputable def c155S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1be601bc0018000), (unpackWindows 20 3 5 0xa528ba5114a45746a294a45748a2918ae2d444056d22b5c5688acad400a88acc54180028000), c155t⟩
theorem c155tll_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tll.values = true := by
  decide +kernel
theorem c155tlr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tlr.values = true := by
  decide +kernel
theorem c155tl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823335410244) c155tll c155tlr (by decide +kernel) c155tll_closed c155tlr_closed
theorem c155trl_closed : every (GhostNGram.checkLocal c155M c155S 2) c155trl.values = true := by
  decide +kernel
theorem c155trr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155trr.values = true := by
  decide +kernel
theorem c155tr_closed : every (GhostNGram.checkLocal c155M c155S 2) c155tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823269923006) c155trl c155trr (by decide +kernel) c155trl_closed c155trr_closed
theorem c155t_closed : every (GhostNGram.checkLocal c155M c155S 2) c155t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2384512169877) c155tl c155tr (by decide +kernel) c155tl_closed c155tr_closed
noncomputable def c155 : VerifiedNonhalting4 := ⟨c155M,
  GhostNGram.check_neverHalts c155M c155S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c155t_closed)⟩
noncomputable def c156M : Machine 4 := unpackMachine4 21805252477
noncomputable def c156tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0f0fc033f0ccfc303f0000c0303000fc0c3f0
noncomputable def c156tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ccffc0fff0fffc3cff003fc30ff033fc03ff0
noncomputable def c156tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c156tlll c156tllr
noncomputable def c156tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcc33f33cfcc0ff300fccccf30f3ccfcf330fcc
noncomputable def c156tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc70ff133fc700f1fff330031003c40ff1
noncomputable def c156tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65484) c156tlrl c156tlrr
noncomputable def c156tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c156tll c156tlr
noncomputable def c156trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303fd303f7c0fd00ff400fdcffc4fff1fffc700fd
noncomputable def c156trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff43ffdcfff4cffdf0ff40ffdc3ff7cffd
noncomputable def c156trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c156trll c156trlr
noncomputable def c156trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ffe30ffbc3fe03ff803fe30008c0fef03fb03fe
noncomputable def c156trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffff33ff0ffff30fff3ffb303f0c3fc33ff
noncomputable def c156trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c156trrl c156trrr
noncomputable def c156tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c156trl c156trr
noncomputable def c156t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c156tl c156tr
noncomputable def c156S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c156t⟩
theorem c156tlll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlll.values = true := by
  decide +kernel
theorem c156tllr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tllr.values = true := by
  decide +kernel
theorem c156tll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c156tlll c156tllr (by decide +kernel) c156tlll_closed c156tllr_closed
theorem c156tlrl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlrl.values = true := by
  decide +kernel
theorem c156tlrr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlrr.values = true := by
  decide +kernel
theorem c156tlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65484) c156tlrl c156tlrr (by decide +kernel) c156tlrl_closed c156tlrr_closed
theorem c156tl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c156tll c156tlr (by decide +kernel) c156tll_closed c156tlr_closed
theorem c156trll_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trll.values = true := by
  decide +kernel
theorem c156trlr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trlr.values = true := by
  decide +kernel
theorem c156trl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c156trll c156trlr (by decide +kernel) c156trll_closed c156trlr_closed
theorem c156trrl_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trrl.values = true := by
  decide +kernel
theorem c156trrr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trrr.values = true := by
  decide +kernel
theorem c156trr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c156trrl c156trrr (by decide +kernel) c156trrl_closed c156trrr_closed
theorem c156tr_closed : every (GhostNGram.checkLocal c156M c156S 2) c156tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c156trl c156trr (by decide +kernel) c156trl_closed c156trr_closed
theorem c156t_closed : every (GhostNGram.checkLocal c156M c156S 2) c156t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c156tl c156tr (by decide +kernel) c156tl_closed c156tr_closed
noncomputable def c156 : VerifiedNonhalting4 := ⟨c156M,
  GhostNGram.check_neverHalts c156M c156S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c156t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
