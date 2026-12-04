import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part188
noncomputable def c183M : Machine 4 := unpackMachine4 1331879457
noncomputable def c183tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19977ad3713465deb4dc019802ad3700035e6bbb0626979aeec134600ab4dc000d77aeec000300abbb0626002aeec0066000048c0000000060134600001804c18000123189a5debbb0
noncomputable def c183tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcc4aef3a2da312bbce8b4cc4aeefa2d331200168b68c48005a2da312bbbe8b400015779990000f5de6660c480002814d1979ad370cc480002810000000ca040004d77999
noncomputable def c183tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27479422172) c183tll c183tlr
noncomputable def c183trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x198bbcd6993462ef35a60198bbbd69806600055a64c1800156993462eef5a600000194c08cc4cd777d1a31335ddf44cc4bd777d1331255de7068c495779c1a312f5ddf440002ef3302
noncomputable def c183trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x189a4d7764f6260000d99d89a3d7764f626855dd93c0033d7764f000d35dd93d89a3d7763f626935dd8fc0030003617a31201e614989a0000617626855dd8fc003157764f
noncomputable def c183tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 877381785682) c183trl c183trr
noncomputable def c183t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1690606517425) c183tl c183tr
noncomputable def c183S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x135ddebb95775de6bbbef35ddeb015600140018000), (unpackWindows 9 3 5 0x313462609a3130600cca31266240030000), c183t⟩
theorem c183tll_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tll.values = true := by
  decide +kernel
theorem c183tlr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tlr.values = true := by
  decide +kernel
theorem c183tl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27479422172) c183tll c183tlr (by decide +kernel) c183tll_closed c183tlr_closed
theorem c183trl_closed : every (GhostNGram.checkLocal c183M c183S 2) c183trl.values = true := by
  decide +kernel
theorem c183trr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183trr.values = true := by
  decide +kernel
theorem c183tr_closed : every (GhostNGram.checkLocal c183M c183S 2) c183tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 877381785682) c183trl c183trr (by decide +kernel) c183trl_closed c183trr_closed
theorem c183t_closed : every (GhostNGram.checkLocal c183M c183S 2) c183t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1690606517425) c183tl c183tr (by decide +kernel) c183tl_closed c183tr_closed
noncomputable def c183 : VerifiedNonhalting4 := ⟨c183M,
  GhostNGram.check_neverHalts c183M c183S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c183t_closed)⟩
noncomputable def c184M : Machine 4 := unpackMachine4 1338247457
noncomputable def c184t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f080fe30c403000f00f1
noncomputable def c184S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c184t⟩
theorem c184t_closed : every (GhostNGram.checkLocal c184M c184S 1) c184t.values = true := by
  decide +kernel
noncomputable def c184 : VerifiedNonhalting4 := ⟨c184M,
  GhostNGram.check_neverHalts c184M c184S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c184t_closed)⟩
noncomputable def c185M : Machine 4 := unpackMachine4 1533447457
noncomputable def c185t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0fe0f0c0f100c003c30c43c2
noncomputable def c185S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c185t⟩
theorem c185t_closed : every (GhostNGram.checkLocal c185M c185S 1) c185t.values = true := by
  decide +kernel
noncomputable def c185 : VerifiedNonhalting4 := ⟨c185M,
  GhostNGram.check_neverHalts c185M c185S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c185t_closed)⟩
noncomputable def c186M : Machine 4 := unpackMachine4 1597447457
noncomputable def c186t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c0fe0f0c0f100c003c30c43c2
noncomputable def c186S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c186t⟩
theorem c186t_closed : every (GhostNGram.checkLocal c186M c186S 1) c186t.values = true := by
  decide +kernel
noncomputable def c186 : VerifiedNonhalting4 := ⟨c186M,
  GhostNGram.check_neverHalts c186M c186S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c186t_closed)⟩
noncomputable def c187M : Machine 4 := unpackMachine4 1725447457
noncomputable def c187t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c0fc30033c0ffe00f0800fe00f0c33f1003c40cf103cf0003003cc0003c0c0c43ff1
noncomputable def c187S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 1 3 2 0x0), c187t⟩
theorem c187t_closed : every (GhostNGram.checkLocal c187M c187S 2) c187t.values = true := by
  decide +kernel
noncomputable def c187 : VerifiedNonhalting4 := ⟨c187M,
  GhostNGram.check_neverHalts c187M c187S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c187t_closed)⟩
noncomputable def c188M : Machine 4 := unpackMachine4 1853447457
noncomputable def c188t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf00f0800fe00f0c00f1000c0003c0c0c40f02
noncomputable def c188S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c188t⟩
theorem c188t_closed : every (GhostNGram.checkLocal c188M c188S 2) c188t.values = true := by
  decide +kernel
noncomputable def c188 : VerifiedNonhalting4 := ⟨c188M,
  GhostNGram.check_neverHalts c188M c188S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c188t_closed)⟩
noncomputable def c189M : Machine 4 := unpackMachine4 1917447457
noncomputable def c189tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc43f31003c433f103cf03031000c0003c030f03c31
noncomputable def c189tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c03c303f0c00cf0000c0c03003f80cfe03ff80f03
noncomputable def c189t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c189tl c189tr
noncomputable def c189S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 1 3 2 0x0), c189t⟩
theorem c189tl_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tl.values = true := by
  decide +kernel
theorem c189tr_closed : every (GhostNGram.checkLocal c189M c189S 2) c189tr.values = true := by
  decide +kernel
theorem c189t_closed : every (GhostNGram.checkLocal c189M c189S 2) c189t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c189tl c189tr (by decide +kernel) c189tl_closed c189tr_closed
noncomputable def c189 : VerifiedNonhalting4 := ⟨c189M,
  GhostNGram.check_neverHalts c189M c189S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c189t_closed)⟩
noncomputable def c190M : Machine 4 := unpackMachine4 2237447457
noncomputable def c190tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff083c2cf08fc230c40f100c003cc0f30f1
noncomputable def c190tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333cff3c3f83f3cfcfff3
noncomputable def c190t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c190tl c190tr
noncomputable def c190S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c190t⟩
theorem c190tl_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tl.values = true := by
  decide +kernel
theorem c190tr_closed : every (GhostNGram.checkLocal c190M c190S 1) c190tr.values = true := by
  decide +kernel
theorem c190t_closed : every (GhostNGram.checkLocal c190M c190S 1) c190t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c190tl c190tr (by decide +kernel) c190tl_closed c190tr_closed
noncomputable def c190 : VerifiedNonhalting4 := ⟨c190M,
  GhostNGram.check_neverHalts c190M c190S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c190t_closed)⟩
noncomputable def c191M : Machine 4 := unpackMachine4 2557447457
noncomputable def c191t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf003f803f303fcc00f1000c0003c0c0c403c2
noncomputable def c191S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c191t⟩
theorem c191t_closed : every (GhostNGram.checkLocal c191M c191S 2) c191t.values = true := by
  decide +kernel
noncomputable def c191 : VerifiedNonhalting4 := ⟨c191M,
  GhostNGram.check_neverHalts c191M c191S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c191t_closed)⟩
noncomputable def c192M : Machine 4 := unpackMachine4 1344647477
noncomputable def c192t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f3c23f0b003c3c4c0200c003c03c43c2
noncomputable def c192S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c192t⟩
theorem c192t_closed : every (GhostNGram.checkLocal c192M c192S 1) c192t.values = true := by
  decide +kernel
noncomputable def c192 : VerifiedNonhalting4 := ⟨c192M,
  GhostNGram.check_neverHalts c192M c192S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c192t_closed)⟩
noncomputable def c193M : Machine 4 := unpackMachine4 1408647477
noncomputable def c193t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf003c0cf3f083c2cf0b003030b0f1300803100c003c03c70c2
noncomputable def c193S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c193t⟩
theorem c193t_closed : every (GhostNGram.checkLocal c193M c193S 1) c193t.values = true := by
  decide +kernel
noncomputable def c193 : VerifiedNonhalting4 := ⟨c193M,
  GhostNGram.check_neverHalts c193M c193S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c193t_closed)⟩
noncomputable def c194M : Machine 4 := unpackMachine4 1472647477
noncomputable def c194t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c003cf08fc2c00c00230080f100c003cc3c43c2
noncomputable def c194S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c194t⟩
theorem c194t_closed : every (GhostNGram.checkLocal c194M c194S 1) c194t.values = true := by
  decide +kernel
noncomputable def c194 : VerifiedNonhalting4 := ⟨c194M,
  GhostNGram.check_neverHalts c194M c194S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c194t_closed)⟩
noncomputable def c195M : Machine 4 := unpackMachine4 1536647477
noncomputable def c195t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf3f08003c00cc020f080f100c003cc3c73c2
noncomputable def c195S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c195t⟩
theorem c195t_closed : every (GhostNGram.checkLocal c195M c195S 1) c195t.values = true := by
  decide +kernel
noncomputable def c195 : VerifiedNonhalting4 := ⟨c195M,
  GhostNGram.check_neverHalts c195M c195S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c195t_closed)⟩
noncomputable def c196M : Machine 4 := unpackMachine4 1664655477
noncomputable def c196t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30083c2c00c0f100c0c3000f00cd
noncomputable def c196S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c196t⟩
theorem c196t_closed : every (GhostNGram.checkLocal c196M c196S 1) c196t.values = true := by
  decide +kernel
noncomputable def c196 : VerifiedNonhalting4 := ⟨c196M,
  GhostNGram.check_neverHalts c196M c196S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c196t_closed)⟩
noncomputable def c197M : Machine 4 := unpackMachine4 1664663477
noncomputable def c197t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c3c230080c2c00c0f1003403c00c0c3000c40cd
noncomputable def c197S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c197t⟩
theorem c197t_closed : every (GhostNGram.checkLocal c197M c197S 1) c197t.values = true := by
  decide +kernel
noncomputable def c197 : VerifiedNonhalting4 := ⟨c197M,
  GhostNGram.check_neverHalts c197M c197S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c197t_closed)⟩
noncomputable def c198M : Machine 4 := unpackMachine4 1664679477
noncomputable def c198t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2c00c00f03c40cd00c0c3000f0c02
noncomputable def c198S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c198t⟩
theorem c198t_closed : every (GhostNGram.checkLocal c198M c198S 1) c198t.values = true := by
  decide +kernel
noncomputable def c198 : VerifiedNonhalting4 := ⟨c198M,
  GhostNGram.check_neverHalts c198M c198S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c198t_closed)⟩
noncomputable def c199M : Machine 4 := unpackMachine4 1664719477
noncomputable def c199tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x67011362d019d384d8b4ce5c2709d00000000ca0400032d32810001365a6600674d965cc00000000600067000058c33960022660ce5a2709d0
noncomputable def c199tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3226cb3b000d09b2cec00332d371772e8044e0cdcba4e13833339709b2969cb3000040300000194c080005a65302339689b29680030003717
noncomputable def c199t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 886239658754) c199tl c199tr
noncomputable def c199S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x13659969ce13022709c1138426c44d800200018000), (unpackWindows 4 3 5 0x19c672c0030000), c199t⟩
theorem c199tl_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tl.values = true := by
  decide +kernel
theorem c199tr_closed : every (GhostNGram.checkLocal c199M c199S 2) c199tr.values = true := by
  decide +kernel
theorem c199t_closed : every (GhostNGram.checkLocal c199M c199S 2) c199t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 886239658754) c199tl c199tr (by decide +kernel) c199tl_closed c199tr_closed
noncomputable def c199 : VerifiedNonhalting4 := ⟨c199M,
  GhostNGram.check_neverHalts c199M c199S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c199t_closed)⟩
noncomputable def c200M : Machine 4 := unpackMachine4 1664735477
noncomputable def c200t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf0f0b0033008cfdf3f7c0203c4c3cf0f3c3000c0c3000f00fd
noncomputable def c200S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c200t⟩
theorem c200t_closed : every (GhostNGram.checkLocal c200M c200S 1) c200t.values = true := by
  decide +kernel
noncomputable def c200 : VerifiedNonhalting4 := ⟨c200M,
  GhostNGram.check_neverHalts c200M c200S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c200t_closed)⟩
noncomputable def c201M : Machine 4 := unpackMachine4 1664791477
noncomputable def c201t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30083c2c00c0f100c0c3000f00fd
noncomputable def c201S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c201t⟩
theorem c201t_closed : every (GhostNGram.checkLocal c201M c201S 1) c201t.values = true := by
  decide +kernel
noncomputable def c201 : VerifiedNonhalting4 := ⟨c201M,
  GhostNGram.check_neverHalts c201M c201S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c201t_closed)⟩
noncomputable def c202M : Machine 4 := unpackMachine4 1664799477
noncomputable def c202tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xce5cdb69d0019d36d97317484db65cca41600227400004db699800000000600067000058c3396002266174800085cc
noncomputable def c202tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a653025d20db4dab4ce5800030200000194c0974801136ad0000000ca0400036d3281019c044dab406736d36ad
noncomputable def c202tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2819056429520) c202tll c202tlr
noncomputable def c202trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1cba011383782e8000100c0030003717000cdb4dc5e905da6da5a339689b696a905a26da5a339769b6969cb30000403
noncomputable def c202trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x82e969b6d0e0ba226db4372e969b6d0c0035a6db3b72e8db4e0de0ba36d3837000c89b6cedcba226db43
noncomputable def c202tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2248953378871) c202trl c202trr
noncomputable def c202t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2818974943778) c202tl c202tr
noncomputable def c202S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9b6cdb4c089da6d44da00200018000), (unpackWindows 8 3 5 0x82e8e5d174800cea416672c0030000), c202t⟩
theorem c202tll_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tll.values = true := by
  decide +kernel
theorem c202tlr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tlr.values = true := by
  decide +kernel
theorem c202tl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2819056429520) c202tll c202tlr (by decide +kernel) c202tll_closed c202tlr_closed
theorem c202trl_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trl.values = true := by
  decide +kernel
theorem c202trr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202trr.values = true := by
  decide +kernel
theorem c202tr_closed : every (GhostNGram.checkLocal c202M c202S 2) c202tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2248953378871) c202trl c202trr (by decide +kernel) c202trl_closed c202trr_closed
theorem c202t_closed : every (GhostNGram.checkLocal c202M c202S 2) c202t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2818974943778) c202tl c202tr (by decide +kernel) c202tl_closed c202tr_closed
noncomputable def c202 : VerifiedNonhalting4 := ⟨c202M,
  GhostNGram.check_neverHalts c202M c202S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c202t_closed)⟩
noncomputable def c203M : Machine 4 := unpackMachine4 1747847477
noncomputable def c203tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f003cc30f3033cc30330000c3003000cc0c330
noncomputable def c203tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0cf30c3c00cf3003cc0fc30ff0000f00c3c
noncomputable def c203tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199920) c203tlll c203tllr
noncomputable def c203tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c0c433310fcc703fcc3cf300fcc33f30ffc
noncomputable def c203tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc008c3f133fc4ccf1303c40cf1c33c43cf1
noncomputable def c203tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c203tlrl c203tlrr
noncomputable def c203tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3900) c203tll c203tlr
noncomputable def c203trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300e30f0833c20ff0803c20fc0830c20f30b03c2
noncomputable def c203trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3b0cce0f33830ce0fc3800cec03380cce
noncomputable def c203trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c203trll c203trlr
noncomputable def c203trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc30f30f0ccfc33003cc0c30cf383fce3000cccc3
noncomputable def c203trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f3ccccf30f3c0ccf0033f00cf3033f0ccf
noncomputable def c203trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53007) c203trrl c203trrr
noncomputable def c203tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c203trl c203trr
noncomputable def c203t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c203tl c203tr
noncomputable def c203S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xccc00), c203t⟩
theorem c203tlll_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tlll.values = true := by
  decide +kernel
theorem c203tllr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tllr.values = true := by
  decide +kernel
theorem c203tll_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199920) c203tlll c203tllr (by decide +kernel) c203tlll_closed c203tllr_closed
theorem c203tlrl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tlrl.values = true := by
  decide +kernel
theorem c203tlrr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tlrr.values = true := by
  decide +kernel
theorem c203tlr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c203tlrl c203tlrr (by decide +kernel) c203tlrl_closed c203tlrr_closed
theorem c203tl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3900) c203tll c203tlr (by decide +kernel) c203tll_closed c203tlr_closed
theorem c203trll_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trll.values = true := by
  decide +kernel
theorem c203trlr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trlr.values = true := by
  decide +kernel
theorem c203trl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c203trll c203trlr (by decide +kernel) c203trll_closed c203trlr_closed
theorem c203trrl_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trrl.values = true := by
  decide +kernel
theorem c203trrr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trrr.values = true := by
  decide +kernel
theorem c203trr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53007) c203trrl c203trrr (by decide +kernel) c203trrl_closed c203trrr_closed
theorem c203tr_closed : every (GhostNGram.checkLocal c203M c203S 2) c203tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c203trl c203trr (by decide +kernel) c203trl_closed c203trr_closed
theorem c203t_closed : every (GhostNGram.checkLocal c203M c203S 2) c203t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c203tl c203tr (by decide +kernel) c203tl_closed c203tr_closed
noncomputable def c203 : VerifiedNonhalting4 := ⟨c203M,
  GhostNGram.check_neverHalts c203M c203S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c203t_closed)⟩
noncomputable def c204M : Machine 4 := unpackMachine4 1757447477
noncomputable def c204tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c30330c03c30c30000c30030030c00330
noncomputable def c204tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c700fcc33f0033cc00f00c3cc30f3033c
noncomputable def c204tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 60) c204tlll c204tllr
noncomputable def c204tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c700f1303c43331c30c4cc310f0c400f1
noncomputable def c204tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3030800c2c03083c02333c4c3f10c0083302
noncomputable def c204tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c204tlrl c204tlrr
noncomputable def c204tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3121) c204tll c204tlr
noncomputable def c204trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0383fc20c038c3c20f30803c2c0f0833c2
noncomputable def c204trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0c0ccc0300c0f0cce0033b00ce03338c003
noncomputable def c204trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c204trll c204trlr
noncomputable def c204trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f3f0ccf3333cc0cf0033f00cf0333ccc0f0303f0c0fc003cc0c33330c000f3003cc30f
noncomputable def c204tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49923) c204trl c204trr
noncomputable def c204t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c204tl c204tr
noncomputable def c204S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0xccc00), c204t⟩
theorem c204tlll_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tlll.values = true := by
  decide +kernel
theorem c204tllr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tllr.values = true := by
  decide +kernel
theorem c204tll_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 60) c204tlll c204tllr (by decide +kernel) c204tlll_closed c204tllr_closed
theorem c204tlrl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tlrl.values = true := by
  decide +kernel
theorem c204tlrr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tlrr.values = true := by
  decide +kernel
theorem c204tlr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c204tlrl c204tlrr (by decide +kernel) c204tlrl_closed c204tlrr_closed
theorem c204tl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3121) c204tll c204tlr (by decide +kernel) c204tll_closed c204tlr_closed
theorem c204trll_closed : every (GhostNGram.checkLocal c204M c204S 2) c204trll.values = true := by
  decide +kernel
theorem c204trlr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204trlr.values = true := by
  decide +kernel
theorem c204trl_closed : every (GhostNGram.checkLocal c204M c204S 2) c204trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c204trll c204trlr (by decide +kernel) c204trll_closed c204trlr_closed
theorem c204trr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204trr.values = true := by
  decide +kernel
theorem c204tr_closed : every (GhostNGram.checkLocal c204M c204S 2) c204tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49923) c204trl c204trr (by decide +kernel) c204trl_closed c204trr_closed
theorem c204t_closed : every (GhostNGram.checkLocal c204M c204S 2) c204t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c204tl c204tr (by decide +kernel) c204tl_closed c204tr_closed
noncomputable def c204 : VerifiedNonhalting4 := ⟨c204M,
  GhostNGram.check_neverHalts c204M c204S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c204t_closed)⟩
noncomputable def c205M : Machine 4 := unpackMachine4 1763847477
noncomputable def c205t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcff3fb00303fbc020f08cfe03c4c31f0c4c3c00c003cf0f0c02
noncomputable def c205S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c205t⟩
theorem c205t_closed : every (GhostNGram.checkLocal c205M c205S 1) c205t.values = true := by
  decide +kernel
noncomputable def c205 : VerifiedNonhalting4 := ⟨c205M,
  GhostNGram.check_neverHalts c205M c205S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c205t_closed)⟩
noncomputable def c206M : Machine 4 := unpackMachine4 1773447477
noncomputable def c206tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b0f133c4c02c0f0c3100c303000f00f1
noncomputable def c206tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0f033f0cf0ffb3fe3f080fec3fb003
noncomputable def c206t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c206tl c206tr
noncomputable def c206S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c206t⟩
theorem c206tl_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tl.values = true := by
  decide +kernel
theorem c206tr_closed : every (GhostNGram.checkLocal c206M c206S 1) c206tr.values = true := by
  decide +kernel
theorem c206t_closed : every (GhostNGram.checkLocal c206M c206S 1) c206t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c206tl c206tr (by decide +kernel) c206tl_closed c206tr_closed
noncomputable def c206 : VerifiedNonhalting4 := ⟨c206M,
  GhostNGram.check_neverHalts c206M c206S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c206t_closed)⟩
noncomputable def c207M : Machine 4 := unpackMachine4 1779847477
noncomputable def c207tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4c3103c40fc00c03f000f03fc
noncomputable def c207tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f003033ccfe0f08c3e03f8ffe
noncomputable def c207t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c207tl c207tr
noncomputable def c207S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c207t⟩
theorem c207tl_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tl.values = true := by
  decide +kernel
theorem c207tr_closed : every (GhostNGram.checkLocal c207M c207S 1) c207tr.values = true := by
  decide +kernel
theorem c207t_closed : every (GhostNGram.checkLocal c207M c207S 1) c207t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c207tl c207tr (by decide +kernel) c207tl_closed c207tr_closed
noncomputable def c207 : VerifiedNonhalting4 := ⟨c207M,
  GhostNGram.check_neverHalts c207M c207S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c207t_closed)⟩
noncomputable def c208M : Machine 4 := unpackMachine4 1789447477
noncomputable def c208tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30020330800f10c0c40f3103fc400fc00ff00ff0000c003f0000f00ffc
noncomputable def c208tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c0fcf00f0c0f0f0033c33fe0fff800fe03f08303e0c3f8c003
noncomputable def c208t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c208tl c208tr
noncomputable def c208S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c208t⟩
theorem c208tl_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tl.values = true := by
  decide +kernel
theorem c208tr_closed : every (GhostNGram.checkLocal c208M c208S 2) c208tr.values = true := by
  decide +kernel
theorem c208t_closed : every (GhostNGram.checkLocal c208M c208S 2) c208t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c208tl c208tr (by decide +kernel) c208tl_closed c208tr_closed
noncomputable def c208 : VerifiedNonhalting4 := ⟨c208M,
  GhostNGram.check_neverHalts c208M c208S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c208t_closed)⟩
noncomputable def c209M : Machine 4 := unpackMachine4 1792647477
noncomputable def c209t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f0b00303c403000f0c02
noncomputable def c209S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c209t⟩
theorem c209t_closed : every (GhostNGram.checkLocal c209M c209S 1) c209t.values = true := by
  decide +kernel
noncomputable def c209 : VerifiedNonhalting4 := ⟨c209M,
  GhostNGram.check_neverHalts c209M c209S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c209t_closed)⟩
noncomputable def c210M : Machine 4 := unpackMachine4 1856647477
noncomputable def c210t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc00cc03003cc0200c003c03c43c2
noncomputable def c210S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c210t⟩
theorem c210t_closed : every (GhostNGram.checkLocal c210M c210S 1) c210t.values = true := by
  decide +kernel
noncomputable def c210 : VerifiedNonhalting4 := ⟨c210M,
  GhostNGram.check_neverHalts c210M c210S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c210t_closed)⟩
noncomputable def c211M : Machine 4 := unpackMachine4 1984655477
noncomputable def c211t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf3f083c2cf0b033c3370f1033403c00c0c3003c4c02
noncomputable def c211S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c211t⟩
theorem c211t_closed : every (GhostNGram.checkLocal c211M c211S 1) c211t.values = true := by
  decide +kernel
noncomputable def c211 : VerifiedNonhalting4 := ⟨c211M,
  GhostNGram.check_neverHalts c211M c211S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c211t_closed)⟩
noncomputable def c212M : Machine 4 := unpackMachine4 1984663477
noncomputable def c212tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c400d033403100c0c3000f00f1
noncomputable def c212tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc0cc00f033f3c2030b0c20f08fc2
noncomputable def c212t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c212tl c212tr
noncomputable def c212S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c212t⟩
theorem c212tl_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tl.values = true := by
  decide +kernel
theorem c212tr_closed : every (GhostNGram.checkLocal c212M c212S 1) c212tr.values = true := by
  decide +kernel
theorem c212t_closed : every (GhostNGram.checkLocal c212M c212S 1) c212t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c212tl c212tr (by decide +kernel) c212tl_closed c212tr_closed
noncomputable def c212 : VerifiedNonhalting4 := ⟨c212M,
  GhostNGram.check_neverHalts c212M c212S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c212t_closed)⟩
noncomputable def c213M : Machine 4 := unpackMachine4 1984679477
noncomputable def c213t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf003c0cf3f083c2cf0b033c3370f1033403c00c0c3003c4c02
noncomputable def c213S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c213t⟩
theorem c213t_closed : every (GhostNGram.checkLocal c213M c213S 1) c213t.values = true := by
  decide +kernel
noncomputable def c213 : VerifiedNonhalting4 := ⟨c213M,
  GhostNGram.check_neverHalts c213M c213S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c213t_closed)⟩
noncomputable def c214M : Machine 4 := unpackMachine4 1984711477
noncomputable def c214tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c080cdc334c0230f00f100c0c3000f30f1
noncomputable def c214tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f03303cf0f3cf08fc23c0bf020f0bfc2
noncomputable def c214t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c214tl c214tr
noncomputable def c214S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c214t⟩
theorem c214tl_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tl.values = true := by
  decide +kernel
theorem c214tr_closed : every (GhostNGram.checkLocal c214M c214S 1) c214tr.values = true := by
  decide +kernel
theorem c214t_closed : every (GhostNGram.checkLocal c214M c214S 1) c214t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c214tl c214tr (by decide +kernel) c214tl_closed c214tr_closed
noncomputable def c214 : VerifiedNonhalting4 := ⟨c214M,
  GhostNGram.check_neverHalts c214M c214S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c214t_closed)⟩
noncomputable def c215M : Machine 4 := unpackMachine4 1984735477
noncomputable def c215tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f4c3c00c0c3000f00f1
noncomputable def c215tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f033033cfc2f0083c2cf0bfc2
noncomputable def c215t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c215tl c215tr
noncomputable def c215S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c215t⟩
theorem c215tl_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tl.values = true := by
  decide +kernel
theorem c215tr_closed : every (GhostNGram.checkLocal c215M c215S 1) c215tr.values = true := by
  decide +kernel
theorem c215t_closed : every (GhostNGram.checkLocal c215M c215S 1) c215t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c215tl c215tr (by decide +kernel) c215tl_closed c215tr_closed
noncomputable def c215 : VerifiedNonhalting4 := ⟨c215M,
  GhostNGram.check_neverHalts c215M c215S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c215t_closed)⟩
noncomputable def c216M : Machine 4 := unpackMachine4 1984791477
noncomputable def c216t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf3f083c2cf0b033c3f70f103f403c00c0c3003c4c02
noncomputable def c216S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c216t⟩
theorem c216t_closed : every (GhostNGram.checkLocal c216M c216S 1) c216t.values = true := by
  decide +kernel
noncomputable def c216 : VerifiedNonhalting4 := ⟨c216M,
  GhostNGram.check_neverHalts c216M c216S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c216t_closed)⟩
noncomputable def c217M : Machine 4 := unpackMachine4 2051847477
noncomputable def c217t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc338fc2033b0330f0b0f13008c3100c003c03c73c2
noncomputable def c217S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c217t⟩
theorem c217t_closed : every (GhostNGram.checkLocal c217M c217S 1) c217t.values = true := by
  decide +kernel
noncomputable def c217 : VerifiedNonhalting4 := ⟨c217M,
  GhostNGram.check_neverHalts c217M c217S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c217t_closed)⟩
noncomputable def c218M : Machine 4 := unpackMachine4 2058247477
noncomputable def c218tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0800230080f100c003c30c70f1
noncomputable def c218tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f033033f0ce3f0800e0338033
noncomputable def c218t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c218tl c218tr
noncomputable def c218S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c218t⟩
theorem c218tl_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tl.values = true := by
  decide +kernel
theorem c218tr_closed : every (GhostNGram.checkLocal c218M c218S 1) c218tr.values = true := by
  decide +kernel
theorem c218t_closed : every (GhostNGram.checkLocal c218M c218S 1) c218t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c218tl c218tr (by decide +kernel) c218tl_closed c218tr_closed
noncomputable def c218 : VerifiedNonhalting4 := ⟨c218M,
  GhostNGram.check_neverHalts c218M c218S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c218t_closed)⟩
noncomputable def c219M : Machine 4 := unpackMachine4 2061447477
noncomputable def c219t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf003c0cfc338fc2033b0330f0b0f13008c3100c003c03c73c2
noncomputable def c219S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c219t⟩
theorem c219t_closed : every (GhostNGram.checkLocal c219M c219S 1) c219t.values = true := by
  decide +kernel
noncomputable def c219 : VerifiedNonhalting4 := ⟨c219M,
  GhostNGram.check_neverHalts c219M c219S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c219t_closed)⟩
noncomputable def c220M : Machine 4 := unpackMachine4 2077447477
noncomputable def c220tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f10ff0c3103c403c00c00f00fc00fc
noncomputable def c220tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc230083c2cf08ff1f3c43f1cfc7ff1
noncomputable def c220tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c220tll c220tlr
noncomputable def c220trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33333f3b0330ccc3ce033b0ce333b3ce
noncomputable def c220trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f003f00f0c3c0cf
noncomputable def c220tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c220trl c220trr
noncomputable def c220t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c220tl c220tr
noncomputable def c220S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c220t⟩
theorem c220tll_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tll.values = true := by
  decide +kernel
theorem c220tlr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tlr.values = true := by
  decide +kernel
theorem c220tl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c220tll c220tlr (by decide +kernel) c220tll_closed c220tlr_closed
theorem c220trl_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trl.values = true := by
  decide +kernel
theorem c220trr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220trr.values = true := by
  decide +kernel
theorem c220tr_closed : every (GhostNGram.checkLocal c220M c220S 1) c220tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c220trl c220trr (by decide +kernel) c220trl_closed c220trr_closed
theorem c220t_closed : every (GhostNGram.checkLocal c220M c220S 1) c220t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c220tl c220tr (by decide +kernel) c220tl_closed c220tr_closed
noncomputable def c220 : VerifiedNonhalting4 := ⟨c220M,
  GhostNGram.check_neverHalts c220M c220S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c220t_closed)⟩
noncomputable def c221M : Machine 4 := unpackMachine4 2083847477
noncomputable def c221tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00b0f13008c3100c003c30f00f1
noncomputable def c221tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f033033c0fecf08fc2ff0b0fe
noncomputable def c221t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c221tl c221tr
noncomputable def c221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c221t⟩
theorem c221tl_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tl.values = true := by
  decide +kernel
theorem c221tr_closed : every (GhostNGram.checkLocal c221M c221S 1) c221tr.values = true := by
  decide +kernel
theorem c221t_closed : every (GhostNGram.checkLocal c221M c221S 1) c221t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c221tl c221tr (by decide +kernel) c221tl_closed c221tr_closed
noncomputable def c221 : VerifiedNonhalting4 := ⟨c221M,
  GhostNGram.check_neverHalts c221M c221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c221t_closed)⟩
noncomputable def c222M : Machine 4 := unpackMachine4 2090247477
noncomputable def c222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08c02f0080f100c003c30c70f1
noncomputable def c222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f033033c0fe3f0bfc230fb0fe
noncomputable def c222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c222tl c222tr
noncomputable def c222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c222t⟩
theorem c222tl_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tl.values = true := by
  decide +kernel
theorem c222tr_closed : every (GhostNGram.checkLocal c222M c222S 1) c222tr.values = true := by
  decide +kernel
theorem c222t_closed : every (GhostNGram.checkLocal c222M c222S 1) c222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c222tl c222tr (by decide +kernel) c222tl_closed c222tr_closed
noncomputable def c222 : VerifiedNonhalting4 := ⟨c222M,
  GhostNGram.check_neverHalts c222M c222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c222t_closed)⟩
noncomputable def c223M : Machine 4 := unpackMachine4 2093447477
noncomputable def c223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0b0f133c4c02c0f0c3100c303000f00f1
noncomputable def c223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333cc0f033f0cf0ffb3fe3f080fec3fb033
noncomputable def c223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c223tl c223tr
noncomputable def c223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c223t⟩
theorem c223tl_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tl.values = true := by
  decide +kernel
theorem c223tr_closed : every (GhostNGram.checkLocal c223M c223S 1) c223tr.values = true := by
  decide +kernel
theorem c223t_closed : every (GhostNGram.checkLocal c223M c223S 1) c223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c223tl c223tr (by decide +kernel) c223tl_closed c223tr_closed
noncomputable def c223 : VerifiedNonhalting4 := ⟨c223M,
  GhostNGram.check_neverHalts c223M c223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c223t_closed)⟩
noncomputable def c224M : Machine 4 := unpackMachine4 2106247477
noncomputable def c224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc3f8fc203fb0330f0b0f13008c3100c003c03c73c2
noncomputable def c224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c224t⟩
theorem c224t_closed : every (GhostNGram.checkLocal c224M c224S 1) c224t.values = true := by
  decide +kernel
noncomputable def c224 : VerifiedNonhalting4 := ⟨c224M,
  GhostNGram.check_neverHalts c224M c224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c224t_closed)⟩
noncomputable def c225M : Machine 4 := unpackMachine4 2112647477
noncomputable def c225t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33f3c23f0b033c3c4c0200c003c03c43c2
noncomputable def c225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c225t⟩
theorem c225t_closed : every (GhostNGram.checkLocal c225M c225S 1) c225t.values = true := by
  decide +kernel
noncomputable def c225 : VerifiedNonhalting4 := ⟨c225M,
  GhostNGram.check_neverHalts c225M c225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c225t_closed)⟩
noncomputable def c226M : Machine 4 := unpackMachine4 2176647477
noncomputable def c226t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf30cffc2c0cfc33cf08c020f080f100c003cc3c4fc2
noncomputable def c226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c226t⟩
theorem c226t_closed : every (GhostNGram.checkLocal c226M c226S 1) c226t.values = true := by
  decide +kernel
noncomputable def c226 : VerifiedNonhalting4 := ⟨c226M,
  GhostNGram.check_neverHalts c226M c226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c226t_closed)⟩
noncomputable def c227M : Machine 4 := unpackMachine4 2304663477
noncomputable def c227t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf0f08c02030b03303340f1003403c00c0cf000c43cd
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c227t⟩
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  decide +kernel
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 2304679477
noncomputable def c228t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30083c2c0cc0f100c0cf000f03cd
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c228t⟩
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  decide +kernel
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 2304759477
noncomputable def c229t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c0cfc33cfc20f0b3c2c0cf3fdc3c43fdc0f003033c003c03c4c02
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c229t⟩
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 1) c229t.values = true := by
  decide +kernel
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 2387847477
noncomputable def c230tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c4ccf10c3c400f1c03c40cf103cf0003cc00f30f30000c00f3033cc30f3c
noncomputable def c230tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc333ccccf3033c00cfc033c0ccfc0f3833c200f3b03c20c00803c230f08c033
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c230t⟩
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tl.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tr.values = true := by
  decide +kernel
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 2) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 2397447477
noncomputable def c231tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00803c2333c40cf1c33c43cf1c03c70f3c003c7003c000c0003c03cf030f1
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc333ccccf3033c00cfc033c0ccfc3cccc03303ccc03ce30f0833c2c0f38cf33
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c231t⟩
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tl.values = true := by
  decide +kernel
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 2) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 2413447477
noncomputable def c232t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c0cfc33f3fe3f083fec0cc3c233c4c0203c403000f303cc3c73c2
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c232t⟩
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 1) c232t.values = true := by
  decide +kernel
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 2419847477
noncomputable def c233tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f133c40fc00c03f000f03fc
noncomputable def c233tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f033033c3fe0f08c3e33f8ffe
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c233t⟩
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tl.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 1) c233tr.values = true := by
  decide +kernel
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 1) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 2429447477
noncomputable def c234tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008cf10fc43fc00c003c03f00f1
noncomputable def c234tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033cffe30f8cfe0ffb033
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c234t⟩
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tl.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 1) c234tr.values = true := by
  decide +kernel
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 1) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 2432647477
noncomputable def c235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33f033cf08fc2c03cc0233080f100c003cc3c43c2
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c235t⟩
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 1) c235t.values = true := by
  decide +kernel
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 2503047477
noncomputable def c236tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2c3c4c02330b03100c003c03f00f1
noncomputable def c236tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3ccf33f08c0ec0cf00f
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c236t⟩
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tl.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 1) c236tr.values = true := by
  decide +kernel
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 1) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 2515847477
noncomputable def c237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cc0ec0cccf303c4c0200c003c03f03c2
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c237t⟩
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 1) c237t.values = true := by
  decide +kernel
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 2547847477
noncomputable def c238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3cc3ec0cccf303c4c0200c003c03f03c2
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c238t⟩
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 1) c238t.values = true := by
  decide +kernel
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 1367047497
noncomputable def c239tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf333ccfc003cc0f00f0c3c033000c3030ccc03f0
noncomputable def c239tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff1c3c4cf10fc73313cc73fcc3f03fc0cc40f1
noncomputable def c239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c239tll c239tlr
noncomputable def c239trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0ccc30f3b3ce300cfc203383c2c308cc2cf0b0ce
noncomputable def c239trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3f30f3c3cc0f003f00f0c3c0cf
noncomputable def c239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c239trl c239trr
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c239t⟩
theorem c239tll_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tll.values = true := by
  decide +kernel
theorem c239tlr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tlr.values = true := by
  decide +kernel
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c239tll c239tlr (by decide +kernel) c239tll_closed c239tlr_closed
theorem c239trl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239trl.values = true := by
  decide +kernel
theorem c239trr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239trr.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c239trl c239trr (by decide +kernel) c239trl_closed c239trr_closed
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 1399047497
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc70f1cff00f133c40fcc3f003c00c3030c0f03fc
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3f3fe300cfc20f0b3c20ff8c0f
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 1408647497
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33cc03cf08fc2c03f0f1330b03100c003c03c43c2
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 1472647497
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c003cf08fc2300c002c0080f100c003cc3c43c2
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 1536647497
noncomputable def c243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf000f003300c3c2cf080f100c003cc3c4fc2
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c243t⟩
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 1) c243t.values = true := by
  decide +kernel
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 1664647497
noncomputable def c244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x300c0cf03c403000f03c2
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c244t⟩
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 1) c244t.values = true := by
  decide +kernel
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 1728655497
noncomputable def c245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08c0303c403000f000d
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c245t⟩
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 1) c245t.values = true := by
  decide +kernel
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 1728663497
noncomputable def c246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2300c00f03c400d00c003c00c40c2
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c246t⟩
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 1) c246t.values = true := by
  decide +kernel
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 1728671497
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f08003300c00d000803100c003c03c40c2
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 1728679497
noncomputable def c248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3c2000cc0303c400d00c003c00c40c2
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c248t⟩
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  decide +kernel
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 1728695497
noncomputable def c249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08c0303c403000f000d
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c249t⟩
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  decide +kernel
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 1728703497
noncomputable def c250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2300c00f03c400d00c003c00c40c2
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c250t⟩
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  decide +kernel
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 1728711497
noncomputable def c251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f08003300c00d000803100c003c03c40c2
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c251t⟩
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  decide +kernel
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 1728719497
noncomputable def c252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c3c2000cc0303c400d00c003c00c40c2
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c252t⟩
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  decide +kernel
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 1728735497
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf7c3c03c403c00c0c30f0c0c3c
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc03f00fcfdf0f40fd33f43c2
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 1728759497
noncomputable def c254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08c0303c403000f003d
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c254t⟩
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  decide +kernel
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 1728783497
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08c0303c403000f003d
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 1728791497
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0f08c03003c03d00c003c03c40c2
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 1799047497
noncomputable def c257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e300c00f03c40c200c003c00c43c2
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c257t⟩
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 1) c257t.values = true := by
  decide +kernel
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 1811847497
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0038c0303c403000f03c2
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 1) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 1815047497
noncomputable def c259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e300c00f03c40c200c003c00c43c2
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c259t⟩
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 1) c259t.values = true := by
  decide +kernel
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 1847047497
noncomputable def c260t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f8c0303c403000f03c2
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c260t⟩
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 1) c260t.values = true := by
  decide +kernel
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 1856647497
noncomputable def c261t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf300c00f03c403000f03c2
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c261t⟩
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 1) c261t.values = true := by
  decide +kernel
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 1984655497
noncomputable def c262t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33cfc20f0b3c230cc0f1c3c403c00c3c30c0f0ccd
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c262t⟩
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  decide +kernel
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 1984663497
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33370f1c03403100c3c3000f00f1
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033cfc2c3083c2cf08c33
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 1984679497
noncomputable def c264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33cc33cf08fc2c03f0f1333403c00c3c3003c43c2
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c264t⟩
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 1) c264t.values = true := by
  decide +kernel
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 1984695497
noncomputable def c265t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccf3f3ccc33f3343c2f0cc0f13cf3f3cf0f0030f0c003c0cf0ccd
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c265t⟩
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  decide +kernel
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 1984703497
noncomputable def c266tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x14759968b072e7665a2c014700768b072e601da2c26b980768b0019c0001631cb9800058c00000000601cb480001809ad200006026b9800058c
noncomputable def c266tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1475a365c472e768d971014759965c472e766597126b9d9965c4051c01d9711cb980765c4051d68da2c1cb9da368b09ae768da2c26b980765c4
noncomputable def c266tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661228832944) c266tlll c266tllr
noncomputable def c266tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x147599662d72e766598b5cb9807662d9ae601d98b4067599662d5cd6000ec94067007662d0000000ca04ce58003b25a396000ec94147007662d
noncomputable def c266tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa46cccb900283b472e400332cccb90028cb332e400346cccb99ae768d98b40030ecccb9019d68d98b41475a3662d72e768d98b400a0ecccb9
noncomputable def c266tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661228832301) c266tlrl c266tlrr
noncomputable def c266tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661229487556) c266tll c266tlr
noncomputable def c266trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1735c6ccb4d33963b46d35735b2ccb4d33971b32d368e5c6ccb4d5cd63b32d34ce5b2ccb4d00291b472e4ce58eccb4da3963b32d368e5b2ccb4d
noncomputable def c266trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5999a52000168e6949735c6d1b4d00000194c080005999a1a5cd6cb46d34ce5c6d1b4d5cd63b46d34ce5b2d1b4da396cb46d368e5c6d1b4d
noncomputable def c266trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2810400545613) c266trll c266trlr
noncomputable def c266trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1735c6cc9dba3963b4676e8e5b2cc9db5cd6cb3276e8e5c6cc9db5cd6000e76e8e58ecc9db5cd6000120c0030003717a396000e76d7358ecc9db
noncomputable def c266trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x291b45d9c00a46cc76700283b45d9c00a32d17675cd71b4676c00a0ecc767a396cb4676d735b2d19dba3971b4676c00a32cc767
noncomputable def c266trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594924800475) c266trrl c266trrr
noncomputable def c266tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 886239659139) c266trl c266trr
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2737642681) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x168daccb00768da2cb44768c6cc65983b300018000), (unpackWindows 10 3 5 0xa4d7372e60a380672e6ba396672c0030000), c266t⟩
theorem c266tlll_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tlll.values = true := by
  decide +kernel
theorem c266tllr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tllr.values = true := by
  decide +kernel
theorem c266tll_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661228832944) c266tlll c266tllr (by decide +kernel) c266tlll_closed c266tllr_closed
theorem c266tlrl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tlrl.values = true := by
  decide +kernel
theorem c266tlrr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tlrr.values = true := by
  decide +kernel
theorem c266tlr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661228832301) c266tlrl c266tlrr (by decide +kernel) c266tlrl_closed c266tlrr_closed
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661229487556) c266tll c266tlr (by decide +kernel) c266tll_closed c266tlr_closed
theorem c266trll_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trll.values = true := by
  decide +kernel
theorem c266trlr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trlr.values = true := by
  decide +kernel
theorem c266trl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2810400545613) c266trll c266trlr (by decide +kernel) c266trll_closed c266trlr_closed
theorem c266trrl_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trrl.values = true := by
  decide +kernel
theorem c266trrr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trrr.values = true := by
  decide +kernel
theorem c266trr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594924800475) c266trrl c266trrr (by decide +kernel) c266trrl_closed c266trrr_closed
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 2) c266tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 886239659139) c266trl c266trr (by decide +kernel) c266trl_closed c266trr_closed
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 2) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2737642681) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 1984735497
noncomputable def c267t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33033fcfd0f08c33f0f00f100c3c3000f0cfd
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c267t⟩
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  decide +kernel
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 1984775497
noncomputable def c268t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c0cfc33cfc20f0b3c230cf0f1cff00f1c0f0030f0c003c0ff0cfd
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c268t⟩
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 1) c268t.values = true := by
  decide +kernel
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 2051847497
noncomputable def c269t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33cccecf08fc230cc0f1c3c703c00c003cf0c43c2
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c269t⟩
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  decide +kernel
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 2058247497
noncomputable def c270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2c3c40020f0bc3100c003c30c40f1
noncomputable def c270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf00ccc33033f0ce003b00e0338cce
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c270t⟩
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  decide +kernel
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 2061447497
noncomputable def c271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33cc333f08ccec03f0f10f0bc3100c003c03c73c2
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c271t⟩
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  decide +kernel
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 2077447497
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcc0f00fcc3f03f000c303003c003c
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc4cf1f0c40f1c3c7cf1
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c272tll c272tlr
noncomputable def c272trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33333f38c330ccc3cecf08fc2333b3ce
noncomputable def c272trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf333c3cfcf3c0cf303c30fcc3f0cf
noncomputable def c272tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c272trl c272trr
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272trl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272trl.values = true := by
  decide +kernel
theorem c272trr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272trr.values = true := by
  decide +kernel
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c272trl c272trr (by decide +kernel) c272trl_closed c272trr_closed
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 2083847497
noncomputable def c273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33033ccfef3f8c33f0c40f100c003cf0f03c2
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c273t⟩
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 1) c273t.values = true := by
  decide +kernel
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 2090247497
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0bc020f0b3c2f0c40f100c003c30c70f1
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f03330cc0cfc3f8cfe30fbc3e03fbcfe
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 2093447497
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf08fc233c7cf10f0bc3103c403c00c3030c0f30f1
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff03c0cfc33cffefff83fe33fbcfecff8c33
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 2099847497
noncomputable def c276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c0cfc33ccfecf08fc230cf0f1f0c40f10ff003000f303ccff03c2
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c276t⟩
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  decide +kernel
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 2106247497
noncomputable def c277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf10f080f1cff3c31c3c40fcc3f003c00c3030c0f03fc
noncomputable def c277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3cc33303c3fe3f08cfecff80cf
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c277t⟩
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tl.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 1) c277tr.values = true := by
  decide +kernel
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 1) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 2112647497
noncomputable def c278t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfc0ccfc2ff08c330f08c02f0080f100c003cc3c73c2
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c278t⟩
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  decide +kernel
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 2176647497
noncomputable def c279t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf30cfc3303c403000f03c2
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  decide +kernel
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 2314247497
noncomputable def c280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc70f1cff00f133c70fcc0f00fcc3c0030c0c00f000f03fc
noncomputable def c280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3cfcf3f0cf303c0cf333c0330f3b3ce00383c2cf08fc20338c33
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c280t⟩
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  decide +kernel
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 2327047497
noncomputable def c281tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf333ccfc003cc0f00f0c3c033000c3030ccc03f0
noncomputable def c281tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff1c3c4cf10fc73313cc73fcc3f03fc0cc40f1
noncomputable def c281tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c281tll c281tlr
noncomputable def c281trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccccf30f3b3ce30ccfc203383c2c308cc2cf0b0ce
noncomputable def c281trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3f30f3c3cc0f003f00f0c3c0cf
noncomputable def c281tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c281trl c281trr
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c281t⟩
theorem c281tll_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tll.values = true := by
  decide +kernel
theorem c281tlr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tlr.values = true := by
  decide +kernel
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c281tll c281tlr (by decide +kernel) c281tll_closed c281tlr_closed
theorem c281trl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trl.values = true := by
  decide +kernel
theorem c281trr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281trr.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c281trl c281trr (by decide +kernel) c281trl_closed c281trr_closed
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 2333447497
noncomputable def c282tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfc333f000fc03cf0cf3c303f0cff0000f00cf0000c0c03030fc0c03c
noncomputable def c282tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ce30f3803c20ffc73ff103f0830f1cc3c4cffc30ff00ffc003c403f1
noncomputable def c282tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c282tll c282tlr
noncomputable def c282trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300f0fc3f3ff3ccfcc3ff30c03c3f33cfccf303333f38303303ccc33f3
noncomputable def c282trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3f3fcf0cf3f33cf03f3c3ccfcf33f30cf0033c30cf0333c03cf
noncomputable def c282tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212751) c282trl c282trr
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c282t⟩
theorem c282tll_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tll.values = true := by
  decide +kernel
theorem c282tlr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tlr.values = true := by
  decide +kernel
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c282tll c282tlr (by decide +kernel) c282tll_closed c282tlr_closed
theorem c282trl_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trl.values = true := by
  decide +kernel
theorem c282trr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282trr.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 2) c282tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212751) c282trl c282trr (by decide +kernel) c282trl_closed c282trr_closed
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 2) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 2359047497
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc70f1cff00f133c40fcc3f003c00c3030c0f03fc
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3f3fe30ccfc20f0b3c20ff8c0f
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 1) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 1) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 2365447497
noncomputable def c284tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff000fc303f0003c000c0c03003fc0c03c
noncomputable def c284tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f080ff100f0830f103ff0cffc003c730f1
noncomputable def c284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c284tll c284tlr
noncomputable def c284trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03f3ff30c03c0ff330ff83033cc0cc3ff3
noncomputable def c284trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3c0fcf0ff3c33cf0c33f30cf00f3f33cf
noncomputable def c284tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 207) c284trl c284trr
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c284t⟩
theorem c284tll_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tll.values = true := by
  decide +kernel
theorem c284tlr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tlr.values = true := by
  decide +kernel
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c284tll c284tlr (by decide +kernel) c284tll_closed c284tlr_closed
theorem c284trl_closed : every (GhostNGram.checkLocal c284M c284S 2) c284trl.values = true := by
  decide +kernel
theorem c284trr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284trr.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 2) c284tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 207) c284trl c284trr (by decide +kernel) c284trl_closed c284trr_closed
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 2) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 2368655497
noncomputable def c285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08c3303c403000f00cd
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c285t⟩
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  decide +kernel
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 2368663497
noncomputable def c286t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf033c0c20f08c3303c400d00c003c00c40cd
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c286t⟩
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  decide +kernel
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 2368679497
noncomputable def c287t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc33003c0cd00c003c03c43c2
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c287t⟩
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  decide +kernel
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 2368695497
noncomputable def c288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcd03cf000f1033c4003c000c0033003cc0033c
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf0cfcc3ff30033c30f303f3403c20c0cc3cf3
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c288t⟩
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tl.values = true := by
  decide +kernel
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 2) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 2) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 2368719497
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcd033c400cd00f340f3c000c0003c00cf000f1
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf0cfcc3ff30033c30f30c0cc033303ccc3cf3
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 2368735497
noncomputable def c290t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cc0cff3f43c230cc0f103f4c3c00c003cf0f0cfd
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c290t⟩
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  decide +kernel
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 2368775497
noncomputable def c291tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5c16dbb6f00ce5812dbc05c1604b6f00ce5b6edbc082e00002a90003012dbb800000000600067000058c72e00002a9000336edbb8
noncomputable def c291tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6700096ad0000000ca0400025b7999000176de665cb836ed5dc72e004b57720b8012d5dc019cdbb57720b836ed5dc
noncomputable def c291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27650086364) c291tll c291tlr
noncomputable def c291trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3396000120e0b800096d500000194c0800036f330272e176ddab60b85db76ad72e096ddab60b825b76ad019d76ddab5cb800096d5
noncomputable def c291trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35db774f339776de0dd705ddb7837000c96ddd3cce5a5b7837000c000dc5cce580098375c1600260dd705a5b7837
noncomputable def c291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1583366538371) c291trl c291trr
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27688400557) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x176dd2dbb6ed025a00240018000), (unpackWindows 7 3 5 0x105c1cb800ce5c16672c0030000), c291t⟩
theorem c291tll_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tll.values = true := by
  decide +kernel
theorem c291tlr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tlr.values = true := by
  decide +kernel
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27650086364) c291tll c291tlr (by decide +kernel) c291tll_closed c291tlr_closed
theorem c291trl_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trl.values = true := by
  decide +kernel
theorem c291trr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291trr.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 2) c291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1583366538371) c291trl c291trr (by decide +kernel) c291trl_closed c291trr_closed
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 2) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27688400557) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 2368791497
noncomputable def c292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08c3303c403000f00fd
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c292t⟩
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  decide +kernel
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 2368799497
noncomputable def c293tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8560dbb6b72158012dadc019cdbb6b71d5836edadc85600002a90067012dadc00000000600067000058c75600002a91d58012dadc
noncomputable def c293tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x675db76d5019c96ddb55d5825b76d5856096ddb55d5800096d5000096de6640005db7999019c0025ab615800096d5
noncomputable def c293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c293tll c293tlr
noncomputable def c293trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xac2a96de0dccea8009837ac2a00260dcceaa5b78373396000120eb0a8000483856176ddb5400000653020000dbccc080030003717
noncomputable def c293trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35db774f33aadbb6f0eb0ab6edbc3000c96ddd3ccea812dbc3ac2b76de0dc003012dbbb000cdbb6eeeb0a812dbc3
noncomputable def c293tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 887680104503) c293trl c293trr
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016585414357) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x176dd2dbb6ed025a00240018000), (unpackWindows 7 3 5 0x15854ceac2b0756003380030000), c293t⟩
theorem c293tll_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tll.values = true := by
  decide +kernel
theorem c293tlr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tlr.values = true := by
  decide +kernel
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c293tll c293tlr (by decide +kernel) c293tll_closed c293tlr_closed
theorem c293trl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293trl.values = true := by
  decide +kernel
theorem c293trr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293trr.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 887680104503) c293trl c293trr (by decide +kernel) c293trl_closed c293trr_closed
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016585414357) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 2451847497
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c203cf000f1033c4003c000c0033003cc0033c
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf0cfcc3ff30033c30f300f380fce0c0cc3cf3
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 2) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 2) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 2455047497
noncomputable def c295tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf333ccfc003cc0f00f0c3c033000c3030ccc03f0
noncomputable def c295tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc4ff1c3c4cf10fc73313cc73fcc3f03fc0cc40f1
noncomputable def c295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c295tll c295tlr
noncomputable def c295trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccccf30f3b3ce30ccfc203383c2c308cc2cf0b0ce
noncomputable def c295trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3f30f3c3cc0f003f00f0c3c0cf
noncomputable def c295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c295trl c295trr
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c295t⟩
theorem c295tll_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tll.values = true := by
  decide +kernel
theorem c295tlr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tlr.values = true := by
  decide +kernel
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c295tll c295tlr (by decide +kernel) c295tll_closed c295tlr_closed
theorem c295trl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295trl.values = true := by
  decide +kernel
theorem c295trr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295trr.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c295trl c295trr (by decide +kernel) c295trl_closed c295trr_closed
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 2487047497
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff133c40f1c3c43f10ff00fcc3f003c00c3030c0f33fc
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cf30cc3fecff80fecf08fc2c3f8c0f
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 1) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 1) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 2496647497
noncomputable def c297t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30cc0cf03c403000f03c2
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c297t⟩
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  decide +kernel
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 1408671597
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0cf0f08003030c00d000803100c003c03c40c2
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 1408751597
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c200f4c0203080f100c003c00c70f1
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033c0c3cf08fc2c00f0c3
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 1408759597
noncomputable def c300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33f00f033c0c33f08c03c30c3c200f4cc203c403000f3031c3c73c2
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c300t⟩
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  decide +kernel
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 1479047597
noncomputable def c301t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c00e030c00f03c40c200c003c00c43c2
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c301t⟩
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  decide +kernel
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 2048663597
noncomputable def c302t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfc03c0cf03cf3c23f0b0f3330b0f1303703100c003c03c43c2
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c302t⟩
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  decide +kernel
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 2119047597
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cfc03c0cf03ccfc2303b0f30f0b0f1330b03100c003c03c73c2
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 2195847597
noncomputable def c304tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf003cc0f033cccc30f000c30300cc33f0
noncomputable def c304tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf1f3c43fcfcf00fcc3f33fc
noncomputable def c304tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c304tll c304tlr
noncomputable def c304trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfcf30fccff3ff380f30f083ce3f38cf3
noncomputable def c304trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cff03cf0ffc3cccf
noncomputable def c304tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c304trl c304trr
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c304t⟩
theorem c304tll_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tll.values = true := by
  decide +kernel
theorem c304tlr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tlr.values = true := by
  decide +kernel
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c304tll c304tlr (by decide +kernel) c304tll_closed c304tlr_closed
theorem c304trl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304trl.values = true := by
  decide +kernel
theorem c304trr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304trr.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c304trl c304trr (by decide +kernel) c304trl_closed c304trr_closed
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 2227847597
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0bcf10fc40f13ff3ffc33c43fc03f30fc00f0030c0c03f0c0f33fc
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccff03c0cff33fff30fccff333ccffefff80f3f3ccc0f
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 2560655217
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x3c2033c03003c400d
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 2624671217
noncomputable def c307t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08003003403003c4002
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c307t⟩
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  decide +kernel
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 2688671217
noncomputable def c308t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2000c00f003400200c003103c40c2
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c308t⟩
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  decide +kernel
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 2752671217
noncomputable def c309t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08003003403003c4002
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c309t⟩
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 1) c309t.values = true := by
  decide +kernel
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 2816671217
noncomputable def c310t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08003003403003c4002
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c310t⟩
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 1) c310t.values = true := by
  decide +kernel
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 2944671217
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08003003403003c4002
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 3008671217
noncomputable def c312t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2000c00f003400200c003103c40c2
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c312t⟩
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  decide +kernel
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 3072671217
noncomputable def c313t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08003003403003c4002
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c313t⟩
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  decide +kernel
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 3136671217
noncomputable def c314t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08003003403003c4002
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c314t⟩
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 1) c314t.values = true := by
  decide +kernel
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 3267871217
noncomputable def c315t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2003803300340cd00c0c3003c4002
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c315t⟩
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 1) c315t.values = true := by
  decide +kernel
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 3271071217
noncomputable def c316t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e03083c200cc00d033403100c0c3003c4002
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c316t⟩
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  decide +kernel
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 3274271217
noncomputable def c317t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2003803300340cd00c0c3003c4002
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c317t⟩
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  decide +kernel
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 3277471217
noncomputable def c318t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2003803300340cd00c0c3003c4002
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c318t⟩
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  decide +kernel
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 3283871217
noncomputable def c319t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2003803300340cd00c0c3003c4002
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c319t⟩
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  decide +kernel
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 3287071217
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c00e03083c200cc00d033403100c0c3003c4002
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 3290271217
noncomputable def c321t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2003803300340cd00c0c3003c4002
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c321t⟩
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  decide +kernel
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 3293471217
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c2003803300340cd00c0c3003c4002
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 3299871217
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c200f803300340cd00c0c3003c4002
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 3303071217
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x8c0d03370cd03c70f100c0c3030c400d
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc3f8033033c03e0f0b3c23f080fe
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 3306271217
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x80cdc3370f100c0c3003c400d
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f033033c03e0f0b3c23f08033
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 3309471217
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd00340cdc3340f100c0c30f0c30f1
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf00ccc33033c03e0f0b3c23f0b03e
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 3315871217
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3343f100343f000c0c3003c00f1
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c033033c0fe00083c200f83fe
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 3319071217
noncomputable def c328t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c200f803300340cd00c0c3003c4002
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c328t⟩
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  decide +kernel
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 3322271217
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf033c03e03083c200cc00d033403100c0c3003c4002
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 3347871217
noncomputable def c330tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f130c43313cc73303cc0c3000c30300cc0031
noncomputable def c330tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f34002c334ccd0f3430d3c3400d0fc4ff130340cd
noncomputable def c330tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c330tll c330tlr
noncomputable def c330trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc380ce003b00e0c383c2cf080c20c0b302c308fc2
noncomputable def c330trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf0c3c0cfc33c0f30fcc0330f3b3ce0ccc00f
noncomputable def c330tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c330trl c330trr
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c330t⟩
theorem c330tll_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tll.values = true := by
  decide +kernel
theorem c330tlr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tlr.values = true := by
  decide +kernel
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c330tll c330tlr (by decide +kernel) c330tll_closed c330tlr_closed
theorem c330trl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330trl.values = true := by
  decide +kernel
theorem c330trr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330trr.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c330trl c330trr (by decide +kernel) c330trl_closed c330trr_closed
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 3379871217
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3343f10034c3100c00f00fc00f1
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c033033c0fe00083c200f83fe
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 3392671217
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c033cf08fc2c0cc002300b0f100c00f100343c2
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 3456671217
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00ccc33f0cc00200c00f100343c2
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 3587871217
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf00f3c000e00f080fc2000cc000d0033400f1000c000f000fc40002
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 3619871217
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33c03cf000f803c203f0800330033403f10003400f0000c03030003c40002
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 2) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 3648671217
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08033003403003c4002
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 3712671217
noncomputable def c337t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c200cc00f003400200c003103c40c2
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c337t⟩
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  decide +kernel
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 3776671217
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c00f300fcc0ff30000803c2000c000f1000340033
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 1 3 2 0x0), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 2) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 2624679217
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc0cf003403003c43c2
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 2752679217
noncomputable def c340t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08003003403003c4002
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c340t⟩
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  decide +kernel
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part188
