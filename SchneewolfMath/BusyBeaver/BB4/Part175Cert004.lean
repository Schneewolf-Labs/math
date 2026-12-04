import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c267M : Machine 4 := unpackMachine4 15397797397
noncomputable def c267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7ccc00c3c303330c31
noncomputable def c267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cffc3ef337c3230fb03f
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c267t⟩
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  decide +kernel
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 15397797577
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcffb03ff0c8c3e0ff80f1c3c4cfc00c3c3030c4ccd
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 15397797597
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3fff0c8c3ec0fc0f1c3c4cfc00c3c3030c4ccd
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 15398117277
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccdf3340cd03c70f1c334cccf333c3000c0c30f030c31
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fcffe0ffb3fefff8c3e33fbcf2f0c8cf2c0fbcfe
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 15910277217
noncomputable def c271tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd3037c0d33340f100c3c3030c70f1
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ff03ff0c8c3ec00c0ff
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c271t⟩
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  decide +kernel
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 16422277217
noncomputable def c272tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3370f13037c0df3c0c3100c3c3033c00f1
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff03f03ff0fff0c8c3ecf34fcdff37033
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c272t⟩
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 16550277217
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8ccdf337c3203c70f100c3c3030c7c0d
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff30fb033c0ffcff
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 1) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 16614277217
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ccdf337c3203c70f100c3c3030c7c0d
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff33cfcf3c0ffcff
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 17699877217
noncomputable def c275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303f03fcc3ecf34c02c0cf0f13334cf000c3c3003c43cd
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c275t⟩
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  decide +kernel
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 18149797217
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf34ccdf3343cdf3c00f100c3c3033c30f1
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffc0fcc3f03fcc03ff3703230fbc03
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 18979237457
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d33370f1f3f00f130340fcc3f0cf000c3c30f3c0cfc
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0fff0cf03f30fcc3ec0ccfcd0f373cdff34c33
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 20579237257
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff1c3fc7cff1c03c7f0cc003c40ff1f0fc003f0c0fc030f0000c0f030cc3c0f0cc
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff00ffc000f33fefcff8c03f0c0fb03cdf0f3730cdf003430cd00f3433fe
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 2) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 2) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 20771237257
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfff1c3fc7cff1c03c7f0cc003c40ff1f0fc003f0c0fc030f0000c0f030cc3c0f0cc
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ff300fc00ff0000f33fefcffb00030c0fb03cdf0f3730cdf003430cd00f3433fe
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 2) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 2) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 20899237257
noncomputable def c280tlll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x16f959988dbbe5666236c05d998d5e00675223a0019d48d770176660000bbd53000096f54c1bd4000f180000000c00524000300df50003c6001402d940
noncomputable def c280tllr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x37d6f95eb416300ba2f37d405deb4df500b7ad1bd405deb46f5be57ad357a5b5da88e896d76a35797b5da8d5e2ed76a23a0bb5da88e85ed76a1bd402deb4
noncomputable def c280tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 231374150040) c280tlll c280tllr
noncomputable def c280tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0xb64c15000959305400000c5016f596f87237d65be1c8000bd51405bd57be1c8df55ef87223a0019dc0163be5a2f3578019dc01635ef872058e5be1c8
noncomputable def c280tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x5be19a37578bbea95df519ddde5bd6d77779df5b5ddde458d76726d163959c9b757800305dd5e00048b63a000122d8e8000c175bd4677779
noncomputable def c280tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 335597605) c280tlrl c280tlrr
noncomputable def c280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 23824033980) c280tll c280tlr
noncomputable def c280trll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x37d57672dd6f5959cb775def866d5d7700f9b5636ef866d56f55d9cb7458c675ba1163b5d6e8757a5bea95d5e5efaa563a17bea958e896faa5636c03e6d5
noncomputable def c280trlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x35de5b7576792000180f5dd7b7576d772edd5da36d7b75768db96dd5da36c01b576d77006d5d80157be3560050002438014bbe35600596f8d5a36cbb7576
noncomputable def c280trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 239819191005) c280trll c280trlr
noncomputable def c280trrl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x598bbe5876e62ef961e3caf96f67d72017bd9c032f96f67d72be5bd9f79800173f00c00bbd9c540000b0f7b0000180e8c00006036e60005cfe3c805ef67
noncomputable def c280trrr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x7aabe5b6fe8aaf96dbfa2a00bb6fdea805edbfa2a017b6fdb9a5be587de696f961f7997be5871665ef961db997be58716696f961dea802edbf
noncomputable def c280trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 238785652103) c280trrl c280trrr
noncomputable def c280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 173006652931) c280trl c280trr
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 153020525205) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 2 6 0x96f5ef2ef96d5ed2edbe501700b006000), (unpackWindows 9 2 6 0xd77df56f58e8163d5e8db005000), c280t⟩
theorem c280tlll_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tlll.values = true := by
  decide +kernel
theorem c280tllr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tllr.values = true := by
  decide +kernel
theorem c280tll_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 231374150040) c280tlll c280tllr (by decide +kernel) c280tlll_closed c280tllr_closed
theorem c280tlrl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tlrl.values = true := by
  decide +kernel
theorem c280tlrr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tlrr.values = true := by
  decide +kernel
theorem c280tlr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 335597605) c280tlrl c280tlrr (by decide +kernel) c280tlrl_closed c280tlrr_closed
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 23824033980) c280tll c280tlr (by decide +kernel) c280tll_closed c280tlr_closed
theorem c280trll_closed : every (GhostNGram.checkLocal c280M c280S 1) c280trll.values = true := by
  decide +kernel
theorem c280trlr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280trlr.values = true := by
  decide +kernel
theorem c280trl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 239819191005) c280trll c280trlr (by decide +kernel) c280trll_closed c280trlr_closed
theorem c280trrl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280trrl.values = true := by
  decide +kernel
theorem c280trrr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280trrr.values = true := by
  decide +kernel
theorem c280trr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 238785652103) c280trrl c280trrr (by decide +kernel) c280trrl_closed c280trrr_closed
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 173006652931) c280trl c280trr (by decide +kernel) c280trl_closed c280trr_closed
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 153020525205) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 21091237257
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003400f103fc4000d00fc000cc000c0f0300c3c0f0cc
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf003300fc303f0000f000300f34303e0cffbc003
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0x3c3f00), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 2) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 2) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 21411237257
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc7cff13ffc40ff1003c700f1c3fc4f0ccc0fc3c3f0cc3c000303c0c030f000fc3f0cc
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03fcc03f003fcf033c00cc3033fc0cf33fe0c0f833fec0f3430cdcc33403cdf0f37f3fe
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 21603237257
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff1fffc7c0f1fc33000f103fc403f0f0fc030f0000c0f030cc3c0f0cc
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00fffcffb0033300fc303ecc0f803cd0c33730cdf0f3433fe
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 20515557277
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc0c0c0fc33f03fc30f033c3c3000c0c3003c3cf0
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f1ff300313333ccc3f33031
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c284tll c284tlr
noncomputable def c284trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c3eff3700230083cdcf34ccd03370cdf334fcd
noncomputable def c284trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff3ffbffe33fbcfecff803f
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trl.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284trr.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 20517157277
noncomputable def c285tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc0c0c0fc33f03fc30f033c3c3000c0c3003c3cf0
noncomputable def c285tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f1ff30c313333ccc3f33c31
noncomputable def c285tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c285tll c285tlr
noncomputable def c285trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f8c3eff37032f0c83cdcf34ccd03370cdf334fcd
noncomputable def c285trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff3ffbffe33fbcfecff803f
noncomputable def c285tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c285trl c285trr
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c285t⟩
theorem c285tll_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tll.values = true := by
  decide +kernel
theorem c285tlr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tlr.values = true := by
  decide +kernel
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c285tll c285tlr (by decide +kernel) c285tll_closed c285tlr_closed
theorem c285trl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285trl.values = true := by
  decide +kernel
theorem c285trr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285trr.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c285trl c285trr (by decide +kernel) c285trl_closed c285trr_closed
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 20515237297
noncomputable def c286tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc033f03cfc0f0f0000c0f0300c3c003f0
noncomputable def c286tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf340ff10c334ffcc3ffc0f0cc3cf3000f1
noncomputable def c286tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c286tll c286tlr
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ffc0fff33ffcc3fff03fc03fff0ffc00ff300ffc03f0cff80fcd0ff34303e0fff8c0ff
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c286t⟩
theorem c286tll_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tll.values = true := by
  decide +kernel
theorem c286tlr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tlr.values = true := by
  decide +kernel
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c286tll c286tlr (by decide +kernel) c286tll_closed c286tlr_closed
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 2) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 2) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 21091237357
noncomputable def c287tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff0f3c03f03fc00f000c3c30fcc0cf0
noncomputable def c287tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334c0d3c340f1fc33cccff303f1
noncomputable def c287tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c287tll c287tlr
noncomputable def c287trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c00cc03cc0ccfe3f34c3e3cf8ffe
noncomputable def c287trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0fff33fcf0c03fc0fc0ff
noncomputable def c287tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12483) c287trl c287trr
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c287t⟩
theorem c287tll_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tll.values = true := by
  decide +kernel
theorem c287tlr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tlr.values = true := by
  decide +kernel
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c287tll c287tlr (by decide +kernel) c287tll_closed c287tlr_closed
theorem c287trl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287trl.values = true := by
  decide +kernel
theorem c287trr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287trr.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12483) c287trl c287trr (by decide +kernel) c287trl_closed c287trr_closed
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 21347237357
noncomputable def c288tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c330c3f0f0fc330f0000c0f0300c3c003f0
noncomputable def c288tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc37fff10cc373ff1003c40ff10ffc4fff1
noncomputable def c288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c288tll c288tlr
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03fcc03f003fcc0f33cffbf3fef03cf303ef0f34303e00f37f30d0c33730cd30f3433fe
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c288t⟩
theorem c288tll_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tll.values = true := by
  decide +kernel
theorem c288tlr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tlr.values = true := by
  decide +kernel
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c288tll c288tlr (by decide +kernel) c288tll_closed c288tlr_closed
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 21731237357
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c34ccd03c43f13037c0cf330cf000c3c300fc3fcc
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0fff3f33fcf03fc0cf0f330f8cfe3ff8cf3
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 1) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 1) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 20643237397
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f1ff300f10333c0cfc33ccc3fc3cf00fc3f3000c3c3033c3ff0
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc3fc3ff3cfcc3fccfc0ff0c0ccfe3ff8c3e0f34fcd3cfb03f
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 21283237397
noncomputable def c291tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0cfc303f03fc3ff003c0cf000c3c30fcc3cf0
noncomputable def c291tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf34ff13337ccd03c4cf13333cccff303f1
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c291tll c291tlr
noncomputable def c291trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfcfe3ffbffe3cfbf3eff34c3ef0f8cfe
noncomputable def c291trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffccfcf3f30ffc3f0cfff3f
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c291t⟩
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tll.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tlr.values = true := by
  decide +kernel
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291trl.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291trr.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 20579237457
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff13ffc400f13c3f3f0fcf03c730f000fc0f030000c300300c3c3c3f0
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc03ffc0030cffbf3fe300ffc3cd0c0fb30cdfc03430cd00f37303e
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262129) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 2) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 2) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262129) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 20771237457
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfffc7cff13ffc40ff1003c700f1c3fc4f0fcc0fc3c3f0cc3c000303c0c030f000fc3f0fc
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300ff300fc00ffc000ff3fe0000fc0030cffbc3cd0c0f803cd0c33730cdc0f3733fe
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258061) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258061) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 20899237457
noncomputable def c294tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f003fc003f00cfc0f3f00c3c0f0f0000c0f030fc0c3f0f0
noncomputable def c294tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cdfc3340ff1fc03430cd3cff0fffc3ffc3fff03c3f000f1
noncomputable def c294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c294tll c294tlr
noncomputable def c294trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffef000fffcd0c0f833fe03f343fcd0cf34f3cdfcf34ffcd
noncomputable def c294trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc3ff03ffccffff03fc03fff00fc00ff303fcc3ff
noncomputable def c294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c294trl c294trr
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c294t⟩
theorem c294tll_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tll.values = true := by
  decide +kernel
theorem c294tlr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tlr.values = true := by
  decide +kernel
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c294tll c294tlr (by decide +kernel) c294tll_closed c294tlr_closed
theorem c294trl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trl.values = true := by
  decide +kernel
theorem c294trr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294trr.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c294trl c294trr (by decide +kernel) c294trl_closed c294trr_closed
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 21411237457
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff1fc0340ff1fc3f000f13ffc403f0f0fc030f0000c0f030cc3c0f0fc
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc03fff033cc0ccf033300fc33fefcffbc3cdcc33403cd0c0fbc033
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 2) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 2) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 21539237457
noncomputable def c296tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff00ffc033f03cfc3f3f03c3c3f0f0000c0f0300c3c003f0
noncomputable def c296tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf37f00d0c337f0cd3fff000f1fffc0f0fc3cff00ff1
noncomputable def c296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c296tll c296tlr
noncomputable def c296trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf00cc303e0cff83ffe0ff34ffcd3cf37f3cd03f37ffcd
noncomputable def c296trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc3ff03ffccffff03fc03fff00fc00ff303fcc3ff
noncomputable def c296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49215) c296trl c296trr
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c296t⟩
theorem c296tll_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tll.values = true := by
  decide +kernel
theorem c296tlr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tlr.values = true := by
  decide +kernel
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c296tll c296tlr (by decide +kernel) c296tll_closed c296tlr_closed
theorem c296trl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296trl.values = true := by
  decide +kernel
theorem c296trr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296trr.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49215) c296trl c296trr (by decide +kernel) c296trl_closed c296trr_closed
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 21603237457
noncomputable def c297tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc03ff00cfc0f3f0fcfc0f0f0fc3c3f030000c0f0300c3c003f0
noncomputable def c297tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd3c337f0f103fc7f00d3fff000f1fffc0f0fc3cff0f0f1
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c297tll c297tlr
noncomputable def c297trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff83ffefff34303efc0f80fcd0ff34f3cd00f3433cdfcf34ffcd
noncomputable def c297trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffff3ffcc3fff0ffc0fff303ffc0ff300ffc03f003fc03ff
noncomputable def c297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c297trl c297trr
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c297t⟩
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tll.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tlr.values = true := by
  decide +kernel
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297trl_closed : every (GhostNGram.checkLocal c297M c297S 2) c297trl.values = true := by
  decide +kernel
theorem c297trr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297trr.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 2) c297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c297trl c297trr (by decide +kernel) c297trl_closed c297trr_closed
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 2) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 21731237457
noncomputable def c298tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc00ff03cfc3f3f00ffc3f0f000fc030f0000c0f0303c3c033f0
noncomputable def c298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3433cdfc03430cdfc337fffc003c43ffc3cff00ffc3fff00ff1
noncomputable def c298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c298tll c298tlr
noncomputable def c298trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3ccc03f0fffbc0333c3cfffcd0c0f83fcdfcf340fcd3ff3433fe
noncomputable def c298trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33fffcfff3cffff3ff03ffcc3fff0fffc0ff003fcc0ff00ffc33ff
noncomputable def c298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c298trl c298trr
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c298t⟩
theorem c298tll_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tll.values = true := by
  decide +kernel
theorem c298tlr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tlr.values = true := by
  decide +kernel
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c298tll c298tlr (by decide +kernel) c298tll_closed c298tlr_closed
theorem c298trl_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trl.values = true := by
  decide +kernel
theorem c298trr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298trr.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 2) c298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c298trl c298trr (by decide +kernel) c298trl_closed c298trr_closed
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 20515237477
noncomputable def c299tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x217c0267586df8d99d61f8598e5507e1263954056d98e5506df0099d6000198d1280050094cc1f3c0003000000000c0051c00030000026344a056c98e550
noncomputable def c299tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x217c00d63d0058e571b401400cc1d000253285400194ca156df00358f5f86365f8c0000031405f84025f8c0058d94dc056c025f8c15b8d97e30002344501
noncomputable def c299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 143851415384) c299tll c299tlr
noncomputable def c299trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x217c98e1666df663859801598db4685f0003c9801498db466df263859a17e3956850050001c39f8599d47d7e126751f456d99d47d6df8e55a15b7c000f26
noncomputable def c299trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x6d48d98e7e15236639f15c663665db5002639f8540098e7df5898d99715c263665c02802634f14c000243df5800090f00a8d98d3df5998d997
noncomputable def c299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 143841091942) c299trl c299trr
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 23296857213) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 2 6 0x6632638d9009000), (unpackWindows 6 2 6 0x7e185f6df15b005000), c299t⟩
theorem c299tll_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tll.values = true := by
  decide +kernel
theorem c299tlr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tlr.values = true := by
  decide +kernel
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 143851415384) c299tll c299tlr (by decide +kernel) c299tll_closed c299tlr_closed
theorem c299trl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299trl.values = true := by
  decide +kernel
theorem c299trr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299trr.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 143841091942) c299trl c299trr (by decide +kernel) c299trl_closed c299trr_closed
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 23296857213) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 20515237497
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0fc00ff0cff803cd0c0f8c03f03fc4f0fc003c430f0000c0f03000fc030cd
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 2) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 20643237597
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc40cd0ff3ffc03c43f0f0f00f000c3c3033c3cfc
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3fff03f03fccff3ff83c30f34c3e33f803f
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 21283237597
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4ccd0ff3ffc03c4ff0f0f0cf000c3c300fc3cfc
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcffcfffc3fccff0ffc3f3c0fccfe3f34c3e3ff80ff
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 23651557217
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcc0300fc0033308c3ec00c0c2c034ccdc3c4030f0c00f100370c2
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 24291557217
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc308cc2cf34ccd0f340c2033400dc0340f100c3c30c3c70cd
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffc0fcff300fc0ff0fcc0f3c3ccc3ecf08fc200cf3f3
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 23076197257
noncomputable def c305t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccc230f80f100c3c300c30ccd
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  decide +kernel
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 23076197357
noncomputable def c306tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333430c00c40f1f3c3ff000c3c30fcc000c
noncomputable def c306tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ff3f08c3e3008f023308f3e
noncomputable def c306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c306tl c306tr
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306tl_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tl.values = true := by
  decide +kernel
theorem c306tr_closed : every (GhostNGram.checkLocal c306M c306S 1) c306tr.values = true := by
  decide +kernel
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c306tl c306tr (by decide +kernel) c306tl_closed c306tr_closed
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 23076197457
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f30fbc3e3308ccdf337cc233c7f3c03c433c00c3c303cf3cf1
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 23204357217
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3c0fcc3e3008cc2000c00d0c3403100c3c3003c4ccd
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 23268357217
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f030c03f00f80c23308c3e03340f10c37c3000c0c300cc4ccd
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 23460357217
noncomputable def c310tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdfcc3cf000c3c300cc3ff0
noncomputable def c310tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3fc0c33f08c3e3cf83c3
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c310t⟩
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tl.values = true := by
  decide +kernel
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 1) c310tr.values = true := by
  decide +kernel
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 23652357217
noncomputable def c311tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330830d3334fcdf3c3ff000c3c30fcc00f1
noncomputable def c311tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ff0c0c0c330f8f3e000c3c3
noncomputable def c311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c311tl c311tr
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311tl_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tl.values = true := by
  decide +kernel
theorem c311tr_closed : every (GhostNGram.checkLocal c311M c311S 1) c311tr.values = true := by
  decide +kernel
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c311tl c311tr (by decide +kernel) c311tl_closed c311tr_closed
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 23844357217
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc0cc0f33308ccdf008c3e0c370f13034c3100c3c3003c730d
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 23908357217
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f3308c3e03cc30d00c3c3003c4ccd
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 24292357217
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcc3e03cc3f30c34ccd00c3c3003c4cc2
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 23204677217
noncomputable def c315tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c20330833cd033c430cd0ff34f3f03ffc0f0f0000c0f0303f3c000f1
noncomputable def c315tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30ffccfff03cfcc0ff333fc0303300fc333e0ff08303e0fcf8033f
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13250) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c315t⟩
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  decide +kernel
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13250) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 23268677217
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308ccd3f340c2f3c3ff000c3c30fcc00f1
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0cff33fc3fc3033f08c3e3cfb03f
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 23332677217
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf08fc23f340c2330bff003c7f3000c3c30f3c0ccd
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fc03fc0fc0c33cf83030f0c33f
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 23460677217
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203c4ccd3f37cf000c3c30fcc3ff0
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0cff33fc3fc3033f08c3e3cfb03f
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 23524677217
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc023c080f13334fcdf3c3ff000c3c30fcc0031
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffcfff03f0cff33f3cf83033308fc230f803f
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 23588677217
noncomputable def c320tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308ccd3f34002f3c3ff000c3c30fcc00f1
noncomputable def c320tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc33fccff0ff000c3033f08c3e3cfb03f
noncomputable def c320t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c320tl c320tr
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320tl_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tl.values = true := by
  decide +kernel
theorem c320tr_closed : every (GhostNGram.checkLocal c320M c320S 1) c320tr.values = true := by
  decide +kernel
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c320tl c320tr (by decide +kernel) c320tl_closed c320tr_closed
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 23652677217
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308ccd3f340c2f3c3ff000c3c30fcc00f1
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0cff33fc3fc30330f8f3e000f03f
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 23780677217
noncomputable def c322tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f340c203c4ccd0f37cf03fc3f3000c3c3033c3ff0
noncomputable def c322tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fc333c0fcc3e0f08fc23cf833f
noncomputable def c322t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c322tl c322tr
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322tl_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tl.values = true := by
  decide +kernel
theorem c322tr_closed : every (GhostNGram.checkLocal c322M c322S 1) c322tr.values = true := by
  decide +kernel
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c322tl c322tr (by decide +kernel) c322tl_closed c322tr_closed
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 23908677217
noncomputable def c323tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203c4ccd3f37cf000c3c30fcc3ff0
noncomputable def c323tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0cff33fc3fc3333f08c3e3cfb03f
noncomputable def c323t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c323tl c323tr
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323tl_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tl.values = true := by
  decide +kernel
theorem c323tr_closed : every (GhostNGram.checkLocal c323M c323S 1) c323tr.values = true := by
  decide +kernel
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c323tl c323tr (by decide +kernel) c323tl_closed c323tr_closed
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 24164677217
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203c4ccd3f37cf000c3c30fcc3ff0
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0cff33fc3fc3333f08c3e3cfb03f
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 24228677217
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203c4ccd3f37cf000c3c30fcc3ff0
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0cff33fc3fc3333f08c3e3cfb03f
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 24292677217
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308ccd3f340c2f3c3ff000c3c30fcc00f1
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc33fccff0ff03cc3f330f8f3e0ccf03f
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 24101157217
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f34ccdf3343cdf3c00f100c3c3033c3c0d
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3ff033c0fc0ff3fcbff233cbcf20fc8c3e
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 23077797297
noncomputable def c328tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3033cc3cf30f0cc000c0f03003fc003cc
noncomputable def c328tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc8f0f200fc830cd3ff3000f103fc430f2
noncomputable def c328tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c328tll c328tlr
noncomputable def c328trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00fc3ffe300fc303e03fc83ff23ffc833fe
noncomputable def c328trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ffc0fff33ffcc3ff303ffc0ff00fffc3ff
noncomputable def c328tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c328trl c328trr
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c328t⟩
theorem c328tll_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tll.values = true := by
  decide +kernel
theorem c328tlr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tlr.values = true := by
  decide +kernel
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c328tll c328tlr (by decide +kernel) c328tll_closed c328tlr_closed
theorem c328trl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328trl.values = true := by
  decide +kernel
theorem c328trr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328trr.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c328trl c328trr (by decide +kernel) c328trl_closed c328trr_closed
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 23077797357
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccf23fc8c3e0cc40f100c3c300f30ccd
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 23077797457
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fccf230f80f100c3c300ff0ccd
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 23077957297
noncomputable def c331tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33400f103fc4f3cc000c0f0303c330ffcc
noncomputable def c331tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc803f20cfc830f20cf340fcd0ff34f0f2
noncomputable def c331tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c331tll c331tlr
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3ffc0fff33ffcc3fff03fc03fff0ffc00ff300ffc03f0cff83ff23ffc8303e0fff8c0ff
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c331t⟩
theorem c331tll_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tll.values = true := by
  decide +kernel
theorem c331tlr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tlr.values = true := by
  decide +kernel
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c331tll c331tlr (by decide +kernel) c331tll_closed c331tlr_closed
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 23078117297
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f33c8c3e0ff80f100c3c303330ccd
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 23206277217
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffc0fc0ff0f0c3f230f803f03c8ccd0f340f100c3c300334cf2
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 23334277217
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcc3e0f0f03f3334cf200c3c3003c43f2
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 23462277217
noncomputable def c335tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c80f13334fcdfcc3cf000c3c300cc3ff0
noncomputable def c335tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffccff0ff0ffc3c33fc8c3e3cfb03f
noncomputable def c335t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c335tl c335tr
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335tl_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tl.values = true := by
  decide +kernel
theorem c335tr_closed : every (GhostNGram.checkLocal c335M c335S 1) c335tr.values = true := by
  decide +kernel
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c335tl c335tr (by decide +kernel) c335tl_closed c335tr_closed
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 23526277217
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0fc3ff3fc8c3e0f0cccd33c833100c3c3003c43f2
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 23590277217
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8ccd3f34332f3c3ff000c3c30fcc00f1
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff33fc3fc3ff030c3c33fc8c3e3cfb03f
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 23654277217
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ccd3f34cf2f3c3ff000c3c30fcc00f1
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff33fc3fc3ff0c0c3c330f8f3e000f03f
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 23846277217
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffc0fcc3e0fcf0ff0fc8fcd33c80f100c3c303334ff2
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 24230277217
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e0fcf03f3334cf200c3c3003c43f2
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 24294277217
noncomputable def c341t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3e0fcf03f3334cf200c3c3003c43f2
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c341t⟩
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  decide +kernel
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 24484677217
noncomputable def c342t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc300fc0c330f8003c30cccd003700d03c4030f0c0031c3c4c02
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c342t⟩
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  decide +kernel
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 24486277217
noncomputable def c343tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd30cb00d03370cd03c70f100c3c3000c400d
noncomputable def c343tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfc300ff03f330c3c3000c0c3c30f3c3
noncomputable def c343t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c343tl c343tr
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c343t⟩
theorem c343tl_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tl.values = true := by
  decide +kernel
theorem c343tr_closed : every (GhostNGram.checkLocal c343M c343S 1) c343tr.values = true := by
  decide +kernel
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c343tl c343tr (by decide +kernel) c343tl_closed c343tr_closed
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 24739237257
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3e330c0f100c3c300c30ccd
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 24739237457
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f330fcc330f8ccdf337c3e33c7f3c03c433c00c3c303cf3cf1
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 24803557217
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300dccc40f1c3c703100c3c3000c4331
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f000c0c3330ccc2cc34ccd3008c3e
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 24803717217
noncomputable def c347tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0dfc3430d03c70f1cc373313cc7c3000c0c300cc7f31
noncomputable def c347tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccc3030f0c3f30fcc2c0fbccdc334ccd3308c3e
noncomputable def c347t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c347tl c347tr
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c347t⟩
theorem c347tl_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tl.values = true := by
  decide +kernel
theorem c347tr_closed : every (GhostNGram.checkLocal c347M c347S 1) c347tr.values = true := by
  decide +kernel
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c347tl c347tr (by decide +kernel) c347tl_closed c347tr_closed
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 24805157217
noncomputable def c348tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0d03c7c0d0c343313cc4c3100c3c30f0c7f31
noncomputable def c348tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3c0fc0c3c30ccc3f3c8c3ef337c3233cb003
noncomputable def c348t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c348tl c348tr
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c348t⟩
theorem c348tl_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tl.values = true := by
  decide +kernel
theorem c348tr_closed : every (GhostNGram.checkLocal c348M c348S 1) c348tr.values = true := by
  decide +kernel
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c348tl c348tr (by decide +kernel) c348tl_closed c348tr_closed
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 24805317217
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333430d3c37f0d3cc7f3100c3c300cc40f1
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fc30ccc3f30fc3e33cbcf230f80c3
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 24868197217
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3430203c4ccd0f37cf03fc3f3000c3c3033c3ff0
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff0f0cfc30cf8f3e330f03f
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 24869957217
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3433203c4ccd0f37cf03fc3f3000c3c3033c3ff0
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff0f0cfc30cf8f3e330f03f
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 24870117217
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33203c83cd03c4ccd3f37cf03fc3f3000c3c3033c3ff0
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffccfc0ffc3fc3c33f0cf3e30f833e330f03f
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 25124677217
noncomputable def c353tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3c0cccf3f008fcdff34c3e33370f1f034c3100c3c3003c7ccd
noncomputable def c353tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0ffff3cfccff3c0ff0ff
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c353t⟩
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tl.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 1) c353tr.values = true := by
  decide +kernel
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 25126277217
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ec0cffcdf334fcdf0cb0f1f034c3100c3c3003c4ccd
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffff3c0ff3f3f3cc3f33fcf0ff
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 25379237457
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc3e33cc0f100c3c300ff0ccd
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 25443237257
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cd00f37c00d3ffc7fff10c33400f1f03c4f0cc000c0f030fc3300ff1
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff00ff00fcfc3f3300ff00330c3cc33fe0c0fb303efcffb30f3
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 2) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 2) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 25443237457
noncomputable def c357tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc03430cd3c3c7f0f103fc4f3fc3fff3f030000c0f0303c3f000f1
noncomputable def c357tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303efc0f83fcd3ff37ffcd3cf37f3cdfc33403cd0cf340fcd
noncomputable def c357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c357tll c357tlr
noncomputable def c357trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffccfff33cfcff3f303fcff0f300fcc30f30fffbc0333c3cc33f3
noncomputable def c357trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffff3ffcc3fff0ffc0fff303ffc0ff300ffc03f003fc03ff
noncomputable def c357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c357trl c357trr
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c357t⟩
theorem c357tll_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tll.values = true := by
  decide +kernel
theorem c357tlr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tlr.values = true := by
  decide +kernel
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c357tll c357tlr (by decide +kernel) c357tll_closed c357tlr_closed
theorem c357trl_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trl.values = true := by
  decide +kernel
theorem c357trr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357trr.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 2) c357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c357trl c357trr (by decide +kernel) c357trl_closed c357trr_closed
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 2) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 25443237477
noncomputable def c358tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x1400cc1d65d00350f400094ca1500000314040021445010005e32855d7c025d841598577611d3c0003000000000c0051c0003001590097611d7e15dd84
noncomputable def c358tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x1578594665d2617d79f74000f260050001c39974000f260052616519d7d7ae47565d86999f5d7c9ae47500586969945649ae4751595eb91d5f761a667d
noncomputable def c358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 135090197565) c358tll c358tlr
noncomputable def c358trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x2a15e18f159261a64df74026b5300a009853d974026b530058578dac00098512b0005e144ac53000090f65d5e17d79f75785f5e754000243c014025333
noncomputable def c358trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 12 0x66485786bdf9215e1af7665e15e9d9900261af7e400986bc5689857a77662615e9d97615eb9b1595e1a64dd7d7869937dd857ae6c5697857a7
noncomputable def c358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 126644414867) c358trl c358trr
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 135100129118) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 2 6 0x5e1261857009000), (unpackWindows 6 2 6 0x75f7dd65d159005000), c358t⟩
theorem c358tll_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tll.values = true := by
  decide +kernel
theorem c358tlr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tlr.values = true := by
  decide +kernel
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 135090197565) c358tll c358tlr (by decide +kernel) c358tll_closed c358tlr_closed
theorem c358trl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trl.values = true := by
  decide +kernel
theorem c358trr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358trr.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 126644414867) c358trl c358trr (by decide +kernel) c358trl_closed c358trr_closed
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 135100129118) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 25507237237
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cf03f30f83fecff80f1c3c700c00c3c303330ccd
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 25507237297
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30f83fe33cc0f100c3c303330ccd
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 25507237337
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334ccc3f300f1f3c3ff000c3c30fcc030c
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3fccf330f8f3e0ff8ff3
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 25507237437
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f33cfcf33ff8c3e0ffbffe3337cfc03c7c3c00c3c3033f3ccd
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 25507237477
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303f33cfcf33ffbc3e0ffbffef3340f13334cfc00c3c30f3f0c3e
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 25507237537
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c300fc0cfc
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcffe33cccfe0fc4ccd30f83fe
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 25507237577
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f30f83fe33cc0f100c3c3033f0ccd
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 35253257
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3334c3e0c30030f0c00f1
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 1315893277
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c230f80f100c3c300c30ccd
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 7715893277
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c0c230f80f100c3c300c30ccd
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 21795893277
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c230f80f100c3c300c30ccd
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 23075893277
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c230f80f100c3c300c30ccd
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 164693277
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0c230f80f100c3c300c30ccd
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 548693277
noncomputable def c372t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cf3e000c3c200080c230f8ccd0c300f1f3c0030f0c3f30ffc0fcd
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c372t⟩
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  decide +kernel
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 612693277
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033cf80030f08fcd0308c3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 804693277
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4f0c00c3c300c33f0c
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3333cccc3ef3340c2c30bc3e
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 1188693277
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf83330f08fcd0308c3e03c7ff00c33f3000c3c30f3c0ccd
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 1252693277
noncomputable def c376t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc33303ccc3e03083c23cf8ccd0c300f1f3c0030f0c3f30ffc0fcd
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  decide +kernel
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 1317493277
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13c33f0c03c430c00c3030f0c330c
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3ef0f80f2f3c4ccdf3370f2
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 8997493277
noncomputable def c378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f33340f230f80f100c3c300c3000d
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  decide +kernel
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 10277493277
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10337ff0f3c0ff00c30f30fcc3c3000c0c300cc0cf0
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf3cf8c0f3c3c03e30f80f20f34fcd0fc833e
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 14117493277
noncomputable def c380t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0f230f80f100c3c300c30ccd
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  decide +kernel
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 21797493277
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333430c03c40cdfcc3cf000c3c300cc3ff0
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fcc3e3f340f20fc8f3e
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 550293277
noncomputable def c382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf3e030c3f20cc80f230f8ccd0c300f1f3c0030f0c3f30ffc0fcd
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  decide +kernel
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 614293277
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c0030c0cc3e03c83f23cf8ccd0c300f1f3c0030f0c3f30ffc0fcd
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 1190293277
noncomputable def c384t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c83f230f80f100c3c300c30ccd
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  decide +kernel
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 1254293277
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303c83f230f80f100c3c300c30ccd
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 99253297
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33334c3e000c30c00c3c3000300f1
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 163253297
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cccd30f80f100c3c300c3000d
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 227413297
noncomputable def c388tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cc0c30f0f0fc3c0300c00cc30330000c030303c0c0c330
noncomputable def c388tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c700f1033c70cf10fc333f0c03c330f0c33c3000f1
noncomputable def c388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c388tll c388tlr
noncomputable def c388trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3e0c0fb33cd3cf3700020c33730cdcf3c400cdc033433cd
noncomputable def c388trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f0f00c300f0f03c3c03f8c003cccf8f33e003f800c3
noncomputable def c388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c388trl c388trr
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c388t⟩
theorem c388tll_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tll.values = true := by
  decide +kernel
theorem c388tlr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tlr.values = true := by
  decide +kernel
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c388tll c388tlr (by decide +kernel) c388tll_closed c388tlr_closed
theorem c388trl_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trl.values = true := by
  decide +kernel
theorem c388trr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388trr.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 2) c388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c388trl c388trr (by decide +kernel) c388trl_closed c388trr_closed
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 2) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 227573297
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c30c30cfc3c0300c00c33033030cc0f030000c0303000cc0f0f0
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf1333c400f1c03c40cf1cfc300031c3c30cf0c0fc30c031
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3852) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc008003e3cf3700020c00b30cd0cf3700cdcf3c400cd0c33733cd
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c330f0c00c3c030c03c3003fb00fe0ccfb333e3ccf8c003
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 6 3 2 0x3f30ccc00), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3852) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
