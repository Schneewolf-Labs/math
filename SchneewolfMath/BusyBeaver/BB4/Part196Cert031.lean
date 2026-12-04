import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c2093M : Machine 4 := unpackMachine4 6168799217
noncomputable def c2093tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x760139da9559804e76a400067722810000000ca0400045232810001bae6274ec50009cd8b31400273600760009ca8000000006000006629180000f9dd72c3ac50009cd8
noncomputable def c2093tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x156ea73beb23f7a9cefac9cab273beb2000e9cefac98ab273beb201fa9cefac800024653820001b914e080038139db1b75804e76a7bd60139da900000194e08000273b91e
noncomputable def c2093tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088238624169) c2093tll c2093tlr
noncomputable def c2093trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xec55731b2762adbae5d1ecc50000b27000f148d85c003e772617eb140002c9c076000050f01d998a543d8ab0000483ef7a9cefac8ec5000048300015cc520c0038003617
noncomputable def c2093trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb77a04e59bfbde813966f01fa04e59bd56e813966f3f7a04e59bfbd60009567559d9dd559cfd60009567b3949ceed5d5660009567b758002559dcab013966f
noncomputable def c2093tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31716522699) c2093trl c2093trr
noncomputable def c2093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3152144481970) c2093tl c2093tr
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x9cef75c8139ceeb9dcab98e6290013148c0018000), (unpackWindows 19 3 5 0x1def6dde9fbd55ba03f5cab3156559ddeb2dd61fac559803b2ce5758ab31476280038000), c2093t⟩
theorem c2093tll_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tll.values = true := by
  decide +kernel
theorem c2093tlr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tlr.values = true := by
  decide +kernel
theorem c2093tl_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088238624169) c2093tll c2093tlr (by decide +kernel) c2093tll_closed c2093tlr_closed
theorem c2093trl_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093trl.values = true := by
  decide +kernel
theorem c2093trr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093trr.values = true := by
  decide +kernel
theorem c2093tr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31716522699) c2093trl c2093trr (by decide +kernel) c2093trl_closed c2093trr_closed
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3152144481970) c2093tl c2093tr (by decide +kernel) c2093tl_closed c2093tr_closed
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 6171847237
noncomputable def c2094tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ccfc000cc0330f000c033003c03f0
noncomputable def c2094tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff333cc3f33ccc03330cc33303cc
noncomputable def c2094tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c2094tlll c2094tllr
noncomputable def c2094tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8032c0c8ff1c3c43f1cfc7ff1
noncomputable def c2094tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbf320ccb3323cc83f2
noncomputable def c2094tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2094tlrl c2094tlrr
noncomputable def c2094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2094tll c2094tlr
noncomputable def c2094trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38f0efc3830ec038c0ef03b30e
noncomputable def c2094trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3333cccc333f3bfce00cfc33
noncomputable def c2094trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c2094trll c2094trlr
noncomputable def c2094trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c00fc03cff333cfcf30fcfff3
noncomputable def c2094trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2094trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13071) c2094trrl c2094trrr
noncomputable def c2094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2094trl c2094trr
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2094t⟩
theorem c2094tlll_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tlll.values = true := by
  decide +kernel
theorem c2094tllr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tllr.values = true := by
  decide +kernel
theorem c2094tll_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c2094tlll c2094tllr (by decide +kernel) c2094tlll_closed c2094tllr_closed
theorem c2094tlrl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tlrl.values = true := by
  decide +kernel
theorem c2094tlrr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tlrr.values = true := by
  decide +kernel
theorem c2094tlr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2094tlrl c2094tlrr (by decide +kernel) c2094tlrl_closed c2094tlrr_closed
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2094tll c2094tlr (by decide +kernel) c2094tll_closed c2094tlr_closed
theorem c2094trll_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trll.values = true := by
  decide +kernel
theorem c2094trlr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trlr.values = true := by
  decide +kernel
theorem c2094trl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c2094trll c2094trlr (by decide +kernel) c2094trll_closed c2094trlr_closed
theorem c2094trrl_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trrl.values = true := by
  decide +kernel
theorem c2094trrr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trrr.values = true := by
  decide +kernel
theorem c2094trr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13071) c2094trrl c2094trrr (by decide +kernel) c2094trrl_closed c2094trrr_closed
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2094trl c2094trr (by decide +kernel) c2094trl_closed c2094trr_closed
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 1) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 6171847277
noncomputable def c2095tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33300ccc3303f000c00f0c3c33f0
noncomputable def c2095tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7fcc0f333cc3f300f1
noncomputable def c2095tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2095tlll c2095tllr
noncomputable def c2095tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303800ec038ff20fcb3f2ffc8f320ccb33230cbff100cb032f0cbf32
noncomputable def c2095tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2095tll c2095tlr
noncomputable def c2095trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3b0ce0f3bf0e0c3b30e3c380ce
noncomputable def c2095trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf33fccfc33ff3803330cc333
noncomputable def c2095trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2095trll c2095trlr
noncomputable def c2095trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f30fc03c30fffcfcf30fccff3003c0cf
noncomputable def c2095tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2095trl c2095trr
noncomputable def c2095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2095tl c2095tr
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2095t⟩
theorem c2095tlll_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tlll.values = true := by
  decide +kernel
theorem c2095tllr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tllr.values = true := by
  decide +kernel
theorem c2095tll_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2095tlll c2095tllr (by decide +kernel) c2095tlll_closed c2095tllr_closed
theorem c2095tlr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tlr.values = true := by
  decide +kernel
theorem c2095tl_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2095tll c2095tlr (by decide +kernel) c2095tll_closed c2095tlr_closed
theorem c2095trll_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095trll.values = true := by
  decide +kernel
theorem c2095trlr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095trlr.values = true := by
  decide +kernel
theorem c2095trl_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2095trll c2095trlr (by decide +kernel) c2095trll_closed c2095trlr_closed
theorem c2095trr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095trr.values = true := by
  decide +kernel
theorem c2095tr_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2095trl c2095trr (by decide +kernel) c2095trl_closed c2095trr_closed
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 1) c2095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2095tl c2095tr (by decide +kernel) c2095tl_closed c2095tr_closed
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 6171847297
noncomputable def c2096tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4fcc0f333ccff30ccc03330cc0fc003003c30f0cfc3ccc
noncomputable def c2096tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03bff2003b3f2fcc83f23fcb332f0c8332c0c8ff1ffc403230c8f32
noncomputable def c2096tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2096tll c2096tlr
noncomputable def c2096trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf33fccfc3300ccc330cccfce0f3b3ce3c3bc0e0c3b30efc3bfce
noncomputable def c2096trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f30fc03c30fffcfcf30fccff3003c0cf
noncomputable def c2096tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2096trl c2096trr
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2096t⟩
theorem c2096tll_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tll.values = true := by
  decide +kernel
theorem c2096tlr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tlr.values = true := by
  decide +kernel
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2096tll c2096tlr (by decide +kernel) c2096tll_closed c2096tlr_closed
theorem c2096trl_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096trl.values = true := by
  decide +kernel
theorem c2096trr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096trr.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2096trl c2096trr (by decide +kernel) c2096trl_closed c2096trr_closed
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 1) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 6171847337
noncomputable def c2097tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc80cf10cfc43ff133fc00fcc000c00f30303c000f1
noncomputable def c2097tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33cc00f33c3c30cf0cfcf0ff303f3b0033c0fcc3ff3
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2097t⟩
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tl.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tr.values = true := by
  decide +kernel
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 6171847377
noncomputable def c2098tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4fcc0f333ccff30ccc03330cc0fc003003c30f0cfc3ccc
noncomputable def c2098tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03bff2003b3f2fcc83f23fcb332f0c8332c0c8ff1ffc403230c8f32
noncomputable def c2098tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2098tll c2098tlr
noncomputable def c2098trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf33fccfc3300ccc330cccfce0f3b3ce3c3bc0e0c3b30efc3bfce
noncomputable def c2098trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f30fc03c30fffcfcf30fccff3003c0cf
noncomputable def c2098tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2098trl c2098trr
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2098t⟩
theorem c2098tll_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tll.values = true := by
  decide +kernel
theorem c2098tlr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tlr.values = true := by
  decide +kernel
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2098tll c2098tlr (by decide +kernel) c2098tll_closed c2098tlr_closed
theorem c2098trl_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098trl.values = true := by
  decide +kernel
theorem c2098trr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098trr.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2098trl c2098trr (by decide +kernel) c2098trl_closed c2098trr_closed
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 1) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 6171847397
noncomputable def c2099tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2ce56eadcd8b3940027363ae50009cd83b95bab73600770009ca800000000600000560918000019dd6070ee50009cd8
noncomputable def c2099tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1dd56e76a6dd70139da9ef5c04e76a6d670139da90000000ca04000412328101dc04e76a4fd70139da9
noncomputable def c2099tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4047317425368) c2099tlll c2099tllr
noncomputable def c2099tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9cee478000246538200019dc8e080038139db93f5d56e76a6dd755b9da9ef5d56e76a40000065382
noncomputable def c2099tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x55acdcefaebbdea73beba000edcefae8fdea73beba55ac9cefae807ea73bebab5ba9cefaeaddea73beba
noncomputable def c2099tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 980663994) c2099tlrl c2099tlrr
noncomputable def c2099tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3120115195305) c2099tll c2099tlr
noncomputable def c2099trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x77560950f72ac000120c0006eb048301dc000143fbdeb73bebab5badcefae8fdeb73bebab77adcefae8ee50000483
noncomputable def c2099trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72ac9ceed5dcab67756c3000e9ceeb2cee56eb0b27000f048dc5ece50000b27eb940002c9fae56775b37
noncomputable def c2099trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538199) c2099trll c2099trlr
noncomputable def c2099trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1fa04e5dbfbd76ead56755ac04e5dbcfd76ead5673f5c002559edd70009567ef5c002559edd76ead567
noncomputable def c2099trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xef7b56e5dbcfded5b976fb77b56e5dbc07ed5b976f3f7a04e5dbedde813976fef7a04e5dbed6ed5b976f
noncomputable def c2099trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3122039854959) c2099trrl c2099trrr
noncomputable def c2099tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3120025343335) c2099trl c2099trr
noncomputable def c2099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34015002298) c2099tl c2099tr
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x9ceeadc8139ceebbac3756d6090013048c0018000), (unpackWindows 17 3 5 0x77bdb77a7ef6d6e80fd55ace55bbd75bae3f5d6b3807775cab39477280038000), c2099t⟩
theorem c2099tlll_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tlll.values = true := by
  decide +kernel
theorem c2099tllr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tllr.values = true := by
  decide +kernel
theorem c2099tll_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4047317425368) c2099tlll c2099tllr (by decide +kernel) c2099tlll_closed c2099tllr_closed
theorem c2099tlrl_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tlrl.values = true := by
  decide +kernel
theorem c2099tlrr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tlrr.values = true := by
  decide +kernel
theorem c2099tlr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 980663994) c2099tlrl c2099tlrr (by decide +kernel) c2099tlrl_closed c2099tlrr_closed
theorem c2099tl_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3120115195305) c2099tll c2099tlr (by decide +kernel) c2099tll_closed c2099tlr_closed
theorem c2099trll_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099trll.values = true := by
  decide +kernel
theorem c2099trlr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099trlr.values = true := by
  decide +kernel
theorem c2099trl_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538199) c2099trll c2099trlr (by decide +kernel) c2099trll_closed c2099trlr_closed
theorem c2099trrl_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099trrl.values = true := by
  decide +kernel
theorem c2099trrr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099trrr.values = true := by
  decide +kernel
theorem c2099trr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3122039854959) c2099trrl c2099trrr (by decide +kernel) c2099trrl_closed c2099trrr_closed
theorem c2099tr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3120025343335) c2099trl c2099trr (by decide +kernel) c2099trl_closed c2099trr_closed
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34015002298) c2099tl c2099tr (by decide +kernel) c2099tl_closed c2099tr_closed
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 6171847477
noncomputable def c2100tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f00fcc3f03f000c00f0c3c33f0
noncomputable def c2100tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc70f10fc7ffc0ff33fc3ff00f1
noncomputable def c2100tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2100tlll c2100tllr
noncomputable def c2100tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303800ec038ff20fcb3f2ffc8f320ccb33230cbff100cb032f0cbf32
noncomputable def c2100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2100tll c2100tlr
noncomputable def c2100trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3bcce0f3bf0e0c3b30e3c38cce
noncomputable def c2100trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf33fccfc33ff3803330cc333
noncomputable def c2100trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c2100trll c2100trlr
noncomputable def c2100trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f30fc03c30fffcfcf30fccff3003c0cf
noncomputable def c2100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2100trl c2100trr
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2100t⟩
theorem c2100tlll_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tlll.values = true := by
  decide +kernel
theorem c2100tllr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tllr.values = true := by
  decide +kernel
theorem c2100tll_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2100tlll c2100tllr (by decide +kernel) c2100tlll_closed c2100tllr_closed
theorem c2100tlr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tlr.values = true := by
  decide +kernel
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2100tll c2100tlr (by decide +kernel) c2100tll_closed c2100tlr_closed
theorem c2100trll_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100trll.values = true := by
  decide +kernel
theorem c2100trlr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100trlr.values = true := by
  decide +kernel
theorem c2100trl_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c2100trll c2100trlr (by decide +kernel) c2100trll_closed c2100trlr_closed
theorem c2100trr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100trr.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2100trl c2100trr (by decide +kernel) c2100trl_closed c2100trr_closed
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 1) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
noncomputable def c2101M : Machine 4 := unpackMachine4 6171847497
noncomputable def c2101tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa6f69be76c80fa26f9db27d369be76c80005f30382000e04df2c4000006538200009be607a9b60137ca90000000ca05f460137ca9a3140026f40000000018000017ccde700760009ba8db140026f437b60137ca9
noncomputable def c2101tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x37bd81376677d3604dd99e9bd8137667ded8002557df46000955fa6d8002557c0fa0137667000e9be670e8c50000a27db14000289c076000050f3b14000120d8aa0000483000e000d85c007a6f9a4f
noncomputable def c2101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3830480608690) c2101tl c2101tr
noncomputable def c2101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x26f9026e00240018000), (unpackWindows 13 3 5 0x6f7ba6f6fa6c0fa000fded94db1f4600ecdb1546280038000), c2101t⟩
theorem c2101tl_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tl.values = true := by
  decide +kernel
theorem c2101tr_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101tr.values = true := by
  decide +kernel
theorem c2101t_closed : every (GhostNGram.checkLocal c2101M c2101S 2) c2101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3830480608690) c2101tl c2101tr (by decide +kernel) c2101tl_closed c2101tr_closed
noncomputable def c2101 : VerifiedNonhalting4 := ⟨c2101M,
  GhostNGram.check_neverHalts c2101M c2101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2101t_closed)⟩
noncomputable def c2102M : Machine 4 := unpackMachine4 6171847537
noncomputable def c2102tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x770139da9659c04e76a7ae50009cd80000000ca04000562328101dc00272a0ee50009cd8000000006000006eb118000019dd6272ce50009cd8
noncomputable def c2102tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7ea73beba65ba9cefae8000273b91e000e9cefae94cb273beba00000194e080004465382b75c04e76a7bd70139da9000e04e76e40006772382
noncomputable def c2102tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1088507059625) c2102tll c2102tlr
noncomputable def c2102trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3ae50000b273b959dd591c0038003717000f588dc5ece50000b2772ac000120c077000050fb77a9cefaebbdea73beba3b94000120c0776eb150f
noncomputable def c2102trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2dde813976fef7a04e5dbc07e813976f65ba04e5dbcfde813976fb75c002559fbd7000956772989ceed5d96700095673f5c002559d4cb013976f
noncomputable def c2102tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 980662987) c2102trl c2102trr
noncomputable def c2102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1090560179898) c2102tl c2102tr
noncomputable def c2102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x4e7604e73baeeb10013588c0018000), (unpackWindows 17 3 5 0x77bdb77a7ef596e80fd532ddebadd71fae659c03b9ca675cab39477280038000), c2102t⟩
theorem c2102tll_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tll.values = true := by
  decide +kernel
theorem c2102tlr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tlr.values = true := by
  decide +kernel
theorem c2102tl_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1088507059625) c2102tll c2102tlr (by decide +kernel) c2102tll_closed c2102tlr_closed
theorem c2102trl_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102trl.values = true := by
  decide +kernel
theorem c2102trr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102trr.values = true := by
  decide +kernel
theorem c2102tr_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 980662987) c2102trl c2102trr (by decide +kernel) c2102trl_closed c2102trr_closed
theorem c2102t_closed : every (GhostNGram.checkLocal c2102M c2102S 2) c2102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1090560179898) c2102tl c2102tr (by decide +kernel) c2102tl_closed c2102tr_closed
noncomputable def c2102 : VerifiedNonhalting4 := ⟨c2102M,
  GhostNGram.check_neverHalts c2102M c2102S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2102t_closed)⟩
noncomputable def c2103M : Machine 4 := unpackMachine4 6171847557
noncomputable def c2103tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2dd70139da90000000ca040006eb1281659c04e76a6ce50009cd800000000600000677589c01dc00272a3ae50009cd8
noncomputable def c2103tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb77a9cefae9ccb273beba65ba9cefae80006772382000e04e76e4000006538200015894e08000273b91e
noncomputable def c2103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4112164036009) c2103tll c2103tlr
noncomputable def c2103trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1dd9dd591ece50000b27eb940002c9c00380037173b94000120dcab000048301dc000143c003eeb1717
noncomputable def c2103trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xef7a04e5dbd96e813976fb77a04e5dbfbd700095673b989ceed5d9670009567b75c002559dccb013976f
noncomputable def c2103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 980662987) c2103trl c2103trr
noncomputable def c2103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4114217156282) c2103tl c2103tr
noncomputable def c2103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x9cec09ce775dd6200240018000), (unpackWindows 13 3 5 0x77bdb77acb75ccb77aeb75ccb380771dcceb9567280038000), c2103t⟩
theorem c2103tll_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tll.values = true := by
  decide +kernel
theorem c2103tlr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tlr.values = true := by
  decide +kernel
theorem c2103tl_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4112164036009) c2103tll c2103tlr (by decide +kernel) c2103tll_closed c2103tlr_closed
theorem c2103trl_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103trl.values = true := by
  decide +kernel
theorem c2103trr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103trr.values = true := by
  decide +kernel
theorem c2103tr_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 980662987) c2103trl c2103trr (by decide +kernel) c2103trl_closed c2103trr_closed
theorem c2103t_closed : every (GhostNGram.checkLocal c2103M c2103S 2) c2103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4114217156282) c2103tl c2103tr (by decide +kernel) c2103tl_closed c2103tr_closed
noncomputable def c2103 : VerifiedNonhalting4 := ⟨c2103M,
  GhostNGram.check_neverHalts c2103M c2103S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2103t_closed)⟩
noncomputable def c2104M : Machine 4 := unpackMachine4 6171847577
noncomputable def c2104tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4ffc0ff33fcfff0cfc03f30fc0fc003003c30f0cfc3cfc
noncomputable def c2104tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03bff2003b3f2fcc83f23fcb332f0c8332c0c8ff1ffc403230c8f32
noncomputable def c2104tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2104tll c2104tlr
noncomputable def c2104trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ccf33fccfc3300ccc330cccfce0f3b3ce3c3bc0e0c3b30efc3bfce
noncomputable def c2104trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fccfc33cccf0f3f30fc03c30fffcfcf30fccff3003c0cf
noncomputable def c2104tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2104trl c2104trr
noncomputable def c2104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2104tl c2104tr
noncomputable def c2104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2104t⟩
theorem c2104tll_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tll.values = true := by
  decide +kernel
theorem c2104tlr_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tlr.values = true := by
  decide +kernel
theorem c2104tl_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2104tll c2104tlr (by decide +kernel) c2104tll_closed c2104tlr_closed
theorem c2104trl_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104trl.values = true := by
  decide +kernel
theorem c2104trr_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104trr.values = true := by
  decide +kernel
theorem c2104tr_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2104trl c2104trr (by decide +kernel) c2104trl_closed c2104trr_closed
theorem c2104t_closed : every (GhostNGram.checkLocal c2104M c2104S 1) c2104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2104tl c2104tr (by decide +kernel) c2104tl_closed c2104tr_closed
noncomputable def c2104 : VerifiedNonhalting4 := ⟨c2104M,
  GhostNGram.check_neverHalts c2104M c2104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2104t_closed)⟩
noncomputable def c2105M : Machine 4 := unpackMachine4 6171847597
noncomputable def c2105tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x659c04e76a4fd70139da90000000ca04000452328101dc04e76a4ee50009cd8b3940027360000677589c00000000600000562918001dc00272a3ae50009cd8
noncomputable def c2105tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x196ea73beba3f7a9cefae8003a73bebab32c9cefae807ea73beba00009194e080006772382ef5c04e76a40038139db900000194e08000273b91e
noncomputable def c2105tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3150091361705) c2105tll c2105tlr
noncomputable def c2105trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b95bac6c9dcab6775647000f148dc5ece50000b27eb940002c9c077000050f01dd58a543dcab0000483ef7a9cefae8ee500004830001bac520c0038003717
noncomputable def c2105trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2dde813976fef7a04e5dbc07e813976f65ba04e5dbcfde813976fb75c002559fbd7000956755989ceed5d96700095673f5c002559eccb013976f
noncomputable def c2105tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 980662987) c2105trl c2105trr
noncomputable def c2105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3152144481978) c2105tl c2105tr
noncomputable def c2105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x273b02739dd7758d6290013148c0018000), (unpackWindows 18 3 5 0x3bdedbbd3f7acb7407ed99672addebadd71fae659c03b956675cab39477280038000), c2105t⟩
theorem c2105tll_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tll.values = true := by
  decide +kernel
theorem c2105tlr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tlr.values = true := by
  decide +kernel
theorem c2105tl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3150091361705) c2105tll c2105tlr (by decide +kernel) c2105tll_closed c2105tlr_closed
theorem c2105trl_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105trl.values = true := by
  decide +kernel
theorem c2105trr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105trr.values = true := by
  decide +kernel
theorem c2105tr_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 980662987) c2105trl c2105trr (by decide +kernel) c2105trl_closed c2105trr_closed
theorem c2105t_closed : every (GhostNGram.checkLocal c2105M c2105S 2) c2105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3152144481978) c2105tl c2105tr (by decide +kernel) c2105tl_closed c2105tr_closed
noncomputable def c2105 : VerifiedNonhalting4 := ⟨c2105M,
  GhostNGram.check_neverHalts c2105M c2105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2105t_closed)⟩
noncomputable def c2106M : Machine 4 := unpackMachine4 6175047217
noncomputable def c2106tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x93155bc6b232c50009ac83b155bc6b20ec50009ac8000000006000005dc918001d80026aa24c50009ac8
noncomputable def c2106tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d978d6ea65960135ba9ce5804d6ea55260135ba90000000ca04000392328101d804d6ea4f960135ba9
noncomputable def c2106tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3488946789064) c2106tlll c2106tllr
noncomputable def c2106tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x62a51adf2cb39ca6b7cb2000f1adf2c8f9ca6b7cb201f29adf2c952ca6b7cb296729adf2c8003a6b7cb200009194e0800026b771e000e04d6ec4f965e35ba9965978d6ea73965e35ba900000194e098a926b7cb2
noncomputable def c2106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1453408345001) c2106tll c2106tlr
noncomputable def c2106trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1d8000143d8a9000048300015bb920f39cc6b7cb254b31adf2c8f9cc6b7cb296731adf2c8ec50000483
noncomputable def c2106trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5498002555d8a926b78bbcb149ade51f2c50000927000e000d85c003b9236179314000249cec556ee927
noncomputable def c2106trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31773725967) c2106trll c2106trlr
noncomputable def c2106trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xce7378d597cf9cde3565f967378d597c07cde3565f967204d597f39c813565f54b378d597d52c813565f62a404d597c07c813565f96595bc555e5960009557ce58002555cf9656f1557ce595bc555cf9c813565f
noncomputable def c2106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1071057507671) c2106trl c2106trr
noncomputable def c2106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33494367410) c2106tl c2106tr
noncomputable def c2106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x135bde35026b5bc6b775dc90012e48c0018000), (unpackWindows 16 3 5 0xce732ce4f9caa5901f2c54b3964b2c3e58a930076658a931476280038000), c2106t⟩
theorem c2106tlll_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tlll.values = true := by
  decide +kernel
theorem c2106tllr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tllr.values = true := by
  decide +kernel
theorem c2106tll_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3488946789064) c2106tlll c2106tllr (by decide +kernel) c2106tlll_closed c2106tllr_closed
theorem c2106tlr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tlr.values = true := by
  decide +kernel
theorem c2106tl_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1453408345001) c2106tll c2106tlr (by decide +kernel) c2106tll_closed c2106tlr_closed
theorem c2106trll_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106trll.values = true := by
  decide +kernel
theorem c2106trlr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106trlr.values = true := by
  decide +kernel
theorem c2106trl_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31773725967) c2106trll c2106trlr (by decide +kernel) c2106trll_closed c2106trlr_closed
theorem c2106trr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106trr.values = true := by
  decide +kernel
theorem c2106tr_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1071057507671) c2106trl c2106trr (by decide +kernel) c2106trl_closed c2106trr_closed
theorem c2106t_closed : every (GhostNGram.checkLocal c2106M c2106S 2) c2106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33494367410) c2106tl c2106tr (by decide +kernel) c2106tl_closed c2106tr_closed
noncomputable def c2106 : VerifiedNonhalting4 := ⟨c2106M,
  GhostNGram.check_neverHalts c2106M c2106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2106t_closed)⟩
noncomputable def c2107M : Machine 4 := unpackMachine4 6181447237
noncomputable def c2107tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc03330cc333000c00c00f0c3c300c
noncomputable def c2107tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f1cf30fccff330f1
noncomputable def c2107tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c2107tll c2107tlr
noncomputable def c2107trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ffbffe00cc3fecfc8ff2ffcb3fe
noncomputable def c2107trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2107tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2107trl c2107trr
noncomputable def c2107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2107tl c2107tr
noncomputable def c2107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2107t⟩
theorem c2107tll_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tll.values = true := by
  decide +kernel
theorem c2107tlr_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tlr.values = true := by
  decide +kernel
theorem c2107tl_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c2107tll c2107tlr (by decide +kernel) c2107tll_closed c2107tlr_closed
theorem c2107trl_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107trl.values = true := by
  decide +kernel
theorem c2107trr_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107trr.values = true := by
  decide +kernel
theorem c2107tr_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2107trl c2107trr (by decide +kernel) c2107trl_closed c2107trr_closed
theorem c2107t_closed : every (GhostNGram.checkLocal c2107M c2107S 1) c2107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2107tl c2107tr (by decide +kernel) c2107tl_closed c2107tr_closed
noncomputable def c2107 : VerifiedNonhalting4 := ⟨c2107M,
  GhostNGram.check_neverHalts c2107M c2107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2107t_closed)⟩
noncomputable def c2108M : Machine 4 := unpackMachine4 6181447297
noncomputable def c2108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8ff10fc73f1ffc40f13f33fcc333003003c30f0f3330f1
noncomputable def c2108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03c033003cffe0ffb3fefff80cf
noncomputable def c2108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2108tl c2108tr
noncomputable def c2108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2108t⟩
theorem c2108tl_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tl.values = true := by
  decide +kernel
theorem c2108tr_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108tr.values = true := by
  decide +kernel
theorem c2108t_closed : every (GhostNGram.checkLocal c2108M c2108S 1) c2108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2108tl c2108tr (by decide +kernel) c2108tl_closed c2108tr_closed
noncomputable def c2108 : VerifiedNonhalting4 := ⟨c2108M,
  GhostNGram.check_neverHalts c2108M c2108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2108t_closed)⟩
noncomputable def c2109M : Machine 4 := unpackMachine4 6181447337
noncomputable def c2109tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f10ffc433cc0ff3000f1333c0cff0000c00c30303c00f0c
noncomputable def c2109tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cc00f3303ccf0fc3ccf03f303ffb0033c30cf0ff3
noncomputable def c2109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2109tl c2109tr
noncomputable def c2109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2109t⟩
theorem c2109tl_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tl.values = true := by
  decide +kernel
theorem c2109tr_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109tr.values = true := by
  decide +kernel
theorem c2109t_closed : every (GhostNGram.checkLocal c2109M c2109S 2) c2109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2109tl c2109tr (by decide +kernel) c2109tl_closed c2109tr_closed
noncomputable def c2109 : VerifiedNonhalting4 := ⟨c2109M,
  GhostNGram.check_neverHalts c2109M c2109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2109t_closed)⟩
noncomputable def c2110M : Machine 4 := unpackMachine4 6181447397
noncomputable def c2110tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x780139da93f6004e76a4009813976c0000000ca0400065b92813c140027363b050009cd8000000006000780009ca800009cb73415650009cd8
noncomputable def c2110tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfdea73bec2577a9cefb08003a73bec201fa9cefb0a0aea73bec200000194e080003725382ef6004e76a60ab0139da9000e04e7704000273b99e
noncomputable def c2110tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1501092355497) c2110tll c2110tlr
noncomputable def c2110trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15650000b273c1404e6cdc0038003817000f96e605fb050000b2782ac000120ecab00004833c149cefb6bb05273beda3c14000120c078000050f
noncomputable def c2110trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15de813986fef7a04e61bc07e813986f82ba04e61bcfde813986fef60002559e0ab000956700009cba93cfd800095675760002559c078272d567
noncomputable def c2110tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2685638331) c2110trl c2110trr
noncomputable def c2110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4114217156290) c2110tl c2110tr
noncomputable def c2110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x32dc81394e5a00240018000), (unpackWindows 15 3 5 0x1def55de9fbd82ba03f60ab77b057607ec00782acaec1478280038000), c2110t⟩
theorem c2110tll_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tll.values = true := by
  decide +kernel
theorem c2110tlr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tlr.values = true := by
  decide +kernel
theorem c2110tl_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1501092355497) c2110tll c2110tlr (by decide +kernel) c2110tll_closed c2110tlr_closed
theorem c2110trl_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110trl.values = true := by
  decide +kernel
theorem c2110trr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110trr.values = true := by
  decide +kernel
theorem c2110tr_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2685638331) c2110trl c2110trr (by decide +kernel) c2110trl_closed c2110trr_closed
theorem c2110t_closed : every (GhostNGram.checkLocal c2110M c2110S 2) c2110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4114217156290) c2110tl c2110tr (by decide +kernel) c2110tl_closed c2110tr_closed
noncomputable def c2110 : VerifiedNonhalting4 := ⟨c2110M,
  GhostNGram.check_neverHalts c2110M c2110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2110t_closed)⟩
noncomputable def c2111M : Machine 4 := unpackMachine4 6181447497
noncomputable def c2111tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc400f10cfc4f3f10cff0f3fc000c0c0f0f03c3f3fc
noncomputable def c2111tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33fc00f0c33cf0cfffffb003303ff83ffe3fff8c00f
noncomputable def c2111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c2111tl c2111tr
noncomputable def c2111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c2111t⟩
theorem c2111tl_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tl.values = true := by
  decide +kernel
theorem c2111tr_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111tr.values = true := by
  decide +kernel
theorem c2111t_closed : every (GhostNGram.checkLocal c2111M c2111S 2) c2111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c2111tl c2111tr (by decide +kernel) c2111tl_closed c2111tr_closed
noncomputable def c2111 : VerifiedNonhalting4 := ⟨c2111M,
  GhostNGram.check_neverHalts c2111M c2111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2111t_closed)⟩
noncomputable def c2112M : Machine 4 := unpackMachine4 6181447537
noncomputable def c2112tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3ea3281531804e76a7b050009cd8002604e5fb0000000328100009cbeb318c50009cd80000000060000065f518001e000272a0f050009cd8
noncomputable def c2112tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7ea73bec2533a9cefb08000273b99e82989cefac8003a73bec2000e04e770400000653823f6004e76a59d80139da9ef6004e76a40005465382
noncomputable def c2112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32213540265) c2112tll c2112tlr
noncomputable def c2112trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x18c50000b27ec140002c9c07865f550f000e000e05c003bea381762ac000120e0ab0000483677a9cefb0bbdea73bec23c14000120c078000050f
noncomputable def c2112trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xef7a04e61bd4ce813986f3f7a04e61bd9de813986f6760002559fbd800095673c149cbd95d4c600095673f60002559c07e813986f
noncomputable def c2112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2243584824895) c2112trl c2112trr
noncomputable def c2112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1090560179906) c2112tl c2112tr
noncomputable def c2112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4e72faa72f0012fa8c0018000), (unpackWindows 16 3 5 0xef7acef4fdea99d01fbdec19d81fb001e0a6320a6760a3c14c6280038000), c2112t⟩
theorem c2112tll_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tll.values = true := by
  decide +kernel
theorem c2112tlr_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tlr.values = true := by
  decide +kernel
theorem c2112tl_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32213540265) c2112tll c2112tlr (by decide +kernel) c2112tll_closed c2112tlr_closed
theorem c2112trl_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112trl.values = true := by
  decide +kernel
theorem c2112trr_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112trr.values = true := by
  decide +kernel
theorem c2112tr_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2243584824895) c2112trl c2112trr (by decide +kernel) c2112trl_closed c2112trr_closed
theorem c2112t_closed : every (GhostNGram.checkLocal c2112M c2112S 2) c2112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1090560179906) c2112tl c2112tr (by decide +kernel) c2112tl_closed c2112tr_closed
noncomputable def c2112 : VerifiedNonhalting4 := ⟨c2112M,
  GhostNGram.check_neverHalts c2112M c2112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2112t_closed)⟩
noncomputable def c2113M : Machine 4 := unpackMachine4 6181447577
noncomputable def c2113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8ff10fc73f1ffc40f13ff3ffc33f003003c30f0f3f30f1
noncomputable def c2113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03c033003cffe0ffb3fefff80cf
noncomputable def c2113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2113tl c2113tr
noncomputable def c2113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2113t⟩
theorem c2113tl_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tl.values = true := by
  decide +kernel
theorem c2113tr_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113tr.values = true := by
  decide +kernel
theorem c2113t_closed : every (GhostNGram.checkLocal c2113M c2113S 1) c2113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2113tl c2113tr (by decide +kernel) c2113tl_closed c2113tr_closed
noncomputable def c2113 : VerifiedNonhalting4 := ⟨c2113M,
  GhostNGram.check_neverHalts c2113M c2113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2113t_closed)⟩
noncomputable def c2114M : Machine 4 := unpackMachine4 6181447597
noncomputable def c2114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8ff10fc73f1ffc40f13ff3ffc33f003003c30f0f3f30f1
noncomputable def c2114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03c033003cffe0ffb3fefff80cf
noncomputable def c2114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2114tl c2114tr
noncomputable def c2114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2114t⟩
theorem c2114tl_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114tl.values = true := by
  decide +kernel
theorem c2114tr_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114tr.values = true := by
  decide +kernel
theorem c2114t_closed : every (GhostNGram.checkLocal c2114M c2114S 1) c2114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2114tl c2114tr (by decide +kernel) c2114tl_closed c2114tr_closed
noncomputable def c2114 : VerifiedNonhalting4 := ⟨c2114M,
  GhostNGram.check_neverHalts c2114M c2114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2114t_closed)⟩
noncomputable def c2115M : Machine 4 := unpackMachine4 6184711217
noncomputable def c2115tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f133c7cf10fc40f100c00f0c3c30f1
noncomputable def c2115tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff20fcb3f23fc8fcdffc4ccdf337fcd
noncomputable def c2115tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2115tll c2115tlr
noncomputable def c2115trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ffbffe00cc3feccf8f3efcfb3fe
noncomputable def c2115trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2115tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2115trl c2115trr
noncomputable def c2115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2115tl c2115tr
noncomputable def c2115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2115t⟩
theorem c2115tll_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tll.values = true := by
  decide +kernel
theorem c2115tlr_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tlr.values = true := by
  decide +kernel
theorem c2115tl_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2115tll c2115tlr (by decide +kernel) c2115tll_closed c2115tlr_closed
theorem c2115trl_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115trl.values = true := by
  decide +kernel
theorem c2115trr_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115trr.values = true := by
  decide +kernel
theorem c2115tr_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2115trl c2115trr (by decide +kernel) c2115trl_closed c2115trr_closed
theorem c2115t_closed : every (GhostNGram.checkLocal c2115M c2115S 1) c2115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2115tl c2115tr (by decide +kernel) c2115tl_closed c2115tr_closed
noncomputable def c2115 : VerifiedNonhalting4 := ⟨c2115M,
  GhostNGram.check_neverHalts c2115M c2115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2115t_closed)⟩
noncomputable def c2116M : Machine 4 := unpackMachine4 6184719217
noncomputable def c2116tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfd70139da9575c04e76a40000003281000198e4a040770139da93b940027363ae50009cd8000000006000770009ca800009cc73415650009cd8
noncomputable def c2116tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xfdea73beba577a9cefae8003a73beba01fa9cefae9caea73beba00000194e08000472538272ac04e76a40038139db9002604e59b4000273b99e
noncomputable def c2116tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4112164036009) c2116tll c2116tlr
noncomputable def c2116trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15650000b27002804e62cc0038003717000f98e5c5fae50000b2772ac000120ecab00004833b949cefb6bae5273beda3b94000120c077000050f
noncomputable def c2116trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15de813976fef7a04e5dbc07e813976f72ba04e5dbcfde813976fef5c002559dcab000956700009cb293cfd70009567575c002559c0772731567
noncomputable def c2116tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023545678663) c2116trl c2116trr
noncomputable def c2116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4114217156282) c2116tl c2116tr
noncomputable def c2116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x331c81394e6200240018000), (unpackWindows 15 3 5 0x1def55de9fbd72ba03f5cab77ae575c7eb80772acaeb9477280038000), c2116t⟩
theorem c2116tll_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tll.values = true := by
  decide +kernel
theorem c2116tlr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tlr.values = true := by
  decide +kernel
theorem c2116tl_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4112164036009) c2116tll c2116tlr (by decide +kernel) c2116tll_closed c2116tlr_closed
theorem c2116trl_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116trl.values = true := by
  decide +kernel
theorem c2116trr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116trr.values = true := by
  decide +kernel
theorem c2116tr_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023545678663) c2116trl c2116trr (by decide +kernel) c2116trl_closed c2116trr_closed
theorem c2116t_closed : every (GhostNGram.checkLocal c2116M c2116S 2) c2116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4114217156282) c2116tl c2116tr (by decide +kernel) c2116tl_closed c2116tr_closed
noncomputable def c2116 : VerifiedNonhalting4 := ⟨c2116M,
  GhostNGram.check_neverHalts c2116M c2116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2116t_closed)⟩
noncomputable def c2117M : Machine 4 := unpackMachine4 6184759217
noncomputable def c2117tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4cf000c00f0c3c3cf0
noncomputable def c2117tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f23ff7ffd0fc83fdffc4cfdf3f73fd
noncomputable def c2117tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2117tll c2117tlr
noncomputable def c2117trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00cf033003cffeffc83fecffbffe
noncomputable def c2117trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2117tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c2117trl c2117trr
noncomputable def c2117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2117tl c2117tr
noncomputable def c2117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2117t⟩
theorem c2117tll_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tll.values = true := by
  decide +kernel
theorem c2117tlr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tlr.values = true := by
  decide +kernel
theorem c2117tl_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2117tll c2117tlr (by decide +kernel) c2117tll_closed c2117tlr_closed
theorem c2117trl_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117trl.values = true := by
  decide +kernel
theorem c2117trr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117trr.values = true := by
  decide +kernel
theorem c2117tr_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c2117trl c2117trr (by decide +kernel) c2117trl_closed c2117trr_closed
theorem c2117t_closed : every (GhostNGram.checkLocal c2117M c2117S 1) c2117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2117tl c2117tr (by decide +kernel) c2117tl_closed c2117tr_closed
noncomputable def c2117 : VerifiedNonhalting4 := ⟨c2117M,
  GhostNGram.check_neverHalts c2117M c2117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2117t_closed)⟩
noncomputable def c2118M : Machine 4 := unpackMachine4 6184799217
noncomputable def c2118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc83f2cfc8ffd33f7cfdfff4ff10fc73f103c403003c30f0c3c7ff1
noncomputable def c2118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfc03c033003cffe0ffb3fefff80cf
noncomputable def c2118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2118tl c2118tr
noncomputable def c2118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2118t⟩
theorem c2118tl_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tl.values = true := by
  decide +kernel
theorem c2118tr_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118tr.values = true := by
  decide +kernel
theorem c2118t_closed : every (GhostNGram.checkLocal c2118M c2118S 1) c2118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2118tl c2118tr (by decide +kernel) c2118tl_closed c2118tr_closed
noncomputable def c2118 : VerifiedNonhalting4 := ⟨c2118M,
  GhostNGram.check_neverHalts c2118M c2118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2118t_closed)⟩
noncomputable def c2119M : Machine 4 := unpackMachine4 6187847237
noncomputable def c2119tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f3300f1c3c700c00c00f0c3c0ccc
noncomputable def c2119tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8ff2ffc83f23fc7ff1f0cb3f2
noncomputable def c2119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2119tll c2119tlr
noncomputable def c2119trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033f0ccffef3f83fecffbffe
noncomputable def c2119trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2119trl c2119trr
noncomputable def c2119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2119tl c2119tr
noncomputable def c2119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2119t⟩
theorem c2119tll_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tll.values = true := by
  decide +kernel
theorem c2119tlr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tlr.values = true := by
  decide +kernel
theorem c2119tl_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2119tll c2119tlr (by decide +kernel) c2119tll_closed c2119tlr_closed
theorem c2119trl_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119trl.values = true := by
  decide +kernel
theorem c2119trr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119trr.values = true := by
  decide +kernel
theorem c2119tr_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2119trl c2119trr (by decide +kernel) c2119trl_closed c2119trr_closed
theorem c2119t_closed : every (GhostNGram.checkLocal c2119M c2119S 1) c2119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2119tl c2119tr (by decide +kernel) c2119tl_closed c2119tr_closed
noncomputable def c2119 : VerifiedNonhalting4 := ⟨c2119M,
  GhostNGram.check_neverHalts c2119M c2119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2119t_closed)⟩
noncomputable def c2120M : Machine 4 := unpackMachine4 6187847277
noncomputable def c2120tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4ccc00c00f0c3c3ccc
noncomputable def c2120tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f8ff2ffc83f2ffc4c32f0cb3f2
noncomputable def c2120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2120tll c2120tlr
noncomputable def c2120trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff8033f0cf3fe33fbcfe0ff8ffe
noncomputable def c2120trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2120trl c2120trr
noncomputable def c2120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2120tl c2120tr
noncomputable def c2120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2120t⟩
theorem c2120tll_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tll.values = true := by
  decide +kernel
theorem c2120tlr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tlr.values = true := by
  decide +kernel
theorem c2120tl_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2120tll c2120tlr (by decide +kernel) c2120tll_closed c2120tlr_closed
theorem c2120trl_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120trl.values = true := by
  decide +kernel
theorem c2120trr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120trr.values = true := by
  decide +kernel
theorem c2120tr_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2120trl c2120trr (by decide +kernel) c2120trl_closed c2120trr_closed
theorem c2120t_closed : every (GhostNGram.checkLocal c2120M c2120S 1) c2120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2120tl c2120tr (by decide +kernel) c2120tl_closed c2120tr_closed
noncomputable def c2120 : VerifiedNonhalting4 := ⟨c2120M,
  GhostNGram.check_neverHalts c2120M c2120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2120t_closed)⟩
noncomputable def c2121M : Machine 4 := unpackMachine4 6187847297
noncomputable def c2121tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4ccc00c00f0c3c3ccc
noncomputable def c2121tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f8ff2ffc83f23fc7ff1f0cb3f2
noncomputable def c2121tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2121tll c2121tlr
noncomputable def c2121trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c033f0ccffef3f83fecffbffe
noncomputable def c2121trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c2121tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c2121trl c2121trr
noncomputable def c2121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2121tl c2121tr
noncomputable def c2121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2121t⟩
theorem c2121tll_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tll.values = true := by
  decide +kernel
theorem c2121tlr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tlr.values = true := by
  decide +kernel
theorem c2121tl_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2121tll c2121tlr (by decide +kernel) c2121tll_closed c2121tlr_closed
theorem c2121trl_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121trl.values = true := by
  decide +kernel
theorem c2121trr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121trr.values = true := by
  decide +kernel
theorem c2121tr_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c2121trl c2121trr (by decide +kernel) c2121trl_closed c2121trr_closed
theorem c2121t_closed : every (GhostNGram.checkLocal c2121M c2121S 1) c2121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2121tl c2121tr (by decide +kernel) c2121tl_closed c2121tr_closed
noncomputable def c2121 : VerifiedNonhalting4 := ⟨c2121M,
  GhostNGram.check_neverHalts c2121M c2121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2121t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
