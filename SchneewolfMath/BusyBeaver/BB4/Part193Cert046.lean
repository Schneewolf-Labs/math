import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c4818M : Machine 4 := unpackMachine4 6238567497
noncomputable def c4818tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x85b75cd5f92d0dd7357e47db75cd5f90efdd7357e485b69cd5f90003d7357e4dbf75cd5f92d0da7357e43bf69cd5f936fda7357e485b60025f900000000180000e000de51f6d80097e4000e9cd5f91f6da7357e4
noncomputable def c4818tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x21b7d735cc901df5cd7325fb7d735cc9b42c9cd7324efb2735cc9dbec9cd73240005735cc97da09cd73261b7a735cc9b6de9cd7324077a735cc901de00272a40002735cc97ede9cd73261682735cc9
noncomputable def c4818tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c4818tlll c4818tllr
noncomputable def c4818tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x36fd813963e000e04e58f8efd813963e00000194e09f680009cd985a0002736400066b938286de0027366d0b5735cc97ede0027364efb5735cc97da15cd73261685735cc9dbed5cd7326db78009cd9
noncomputable def c4818tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x77e6b9ddadbed9ae770ad0b66b9dc2b42c04e7708efb0139dc2dbec04e7708efb66b9dc27db79ae58fb6fde6b963eb4379ae58f8003e6b963e7db604e58fa16d813963e3bf79ae58fa16de6b963e
noncomputable def c4818tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3096001615422) c4818tlrl c4818tlrr
noncomputable def c4818tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3141725805769) c4818tll c4818tlr
noncomputable def c4818trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xdbe404e6acc0090139ab33be404e6acdf680000b2700015cb247edb78000b2785a00002c9c077800050fdbec000120ed0b000048385a19ae776a1b7e6b9ddab6df9ae7769f6866b9dda3bd4000120c000272c91f
noncomputable def c4818trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x77e6b9b577da004e6d5e1680139b5786de04e6d5c0778139b577ede04e6d5edb78139b577da59ae6acf6f966b9ab3b4259ae6acc00966b9ab37da404e6ace1690139ab33be59ae6ace16966b9ab3
noncomputable def c4818trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3094793657011) c4818trll c4818trlr
noncomputable def c4818trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1fb7a72c96fb42d5cd619c077a72c96f3bed5cd619f6fb2735867b42c9cd619f6fb5735867b42c002619cefb0009867dbec002619df6866b9b5786df9ae6d5edb7e6b9b5785a19ae6d5cefb2735867
noncomputable def c4818trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2d0b572c96f3bed5cb25bf6fb572c96f7da15cb25be1b7d72c96fb6df5cb25be168572c96f01df5cb25bf6fb272c96fb42c9cb25be168272c96fb6de9cb25bdf68272c96f3bec9cb25bdfb7d72c96f
noncomputable def c4818trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2317041715567) c4818trrl c4818trrr
noncomputable def c4818tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2179669400407) c4818trl c4818trr
noncomputable def c4818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2179669401050) c4818tl c4818tr
noncomputable def c4818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19ae409cd7354e6a00240018000), (unpackWindows 16 3 5 0x85b6fb6ed0dedfb3bf7685b6fb1df685a0fb42db7c36f7ede03bc0038000), c4818t⟩
theorem c4818tlll_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818tlll.values = true := by
  decide +kernel
theorem c4818tllr_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818tllr.values = true := by
  decide +kernel
theorem c4818tll_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c4818tlll c4818tllr (by decide +kernel) c4818tlll_closed c4818tllr_closed
theorem c4818tlrl_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818tlrl.values = true := by
  decide +kernel
theorem c4818tlrr_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818tlrr.values = true := by
  decide +kernel
theorem c4818tlr_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3096001615422) c4818tlrl c4818tlrr (by decide +kernel) c4818tlrl_closed c4818tlrr_closed
theorem c4818tl_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3141725805769) c4818tll c4818tlr (by decide +kernel) c4818tll_closed c4818tlr_closed
theorem c4818trll_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818trll.values = true := by
  decide +kernel
theorem c4818trlr_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818trlr.values = true := by
  decide +kernel
theorem c4818trl_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3094793657011) c4818trll c4818trlr (by decide +kernel) c4818trll_closed c4818trlr_closed
theorem c4818trrl_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818trrl.values = true := by
  decide +kernel
theorem c4818trrr_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818trrr.values = true := by
  decide +kernel
theorem c4818trr_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2317041715567) c4818trrl c4818trrr (by decide +kernel) c4818trrl_closed c4818trrr_closed
theorem c4818tr_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2179669400407) c4818trl c4818trr (by decide +kernel) c4818trl_closed c4818trr_closed
theorem c4818t_closed : every (GhostNGram.checkLocal c4818M c4818S 2) c4818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2179669401050) c4818tl c4818tr (by decide +kernel) c4818tl_closed c4818tr_closed
noncomputable def c4818 : VerifiedNonhalting4 := ⟨c4818M,
  GhostNGram.check_neverHalts c4818M c4818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4818t_closed)⟩
noncomputable def c4819M : Machine 4 := unpackMachine4 6244967497
noncomputable def c4819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cfc0f0ff8ffefff8cf1f3c7cfc00c0cfc03c43f2
noncomputable def c4819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4819t⟩
theorem c4819t_closed : every (GhostNGram.checkLocal c4819M c4819S 1) c4819t.values = true := by
  decide +kernel
noncomputable def c4819 : VerifiedNonhalting4 := ⟨c4819M,
  GhostNGram.check_neverHalts c4819M c4819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4819t_closed)⟩
noncomputable def c4820M : Machine 4 := unpackMachine4 6254567497
noncomputable def c4820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbcf10fcb3f203c70f100c0cfcf3f0cf1
noncomputable def c4820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f00ff03cccffff80330ffb3fe3ffb033
noncomputable def c4820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c4820tl c4820tr
noncomputable def c4820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4820t⟩
theorem c4820tl_closed : every (GhostNGram.checkLocal c4820M c4820S 1) c4820tl.values = true := by
  decide +kernel
theorem c4820tr_closed : every (GhostNGram.checkLocal c4820M c4820S 1) c4820tr.values = true := by
  decide +kernel
theorem c4820t_closed : every (GhostNGram.checkLocal c4820M c4820S 1) c4820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c4820tl c4820tr (by decide +kernel) c4820tl_closed c4820tr_closed
noncomputable def c4820 : VerifiedNonhalting4 := ⟨c4820M,
  GhostNGram.check_neverHalts c4820M c4820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4820t_closed)⟩
noncomputable def c4821M : Machine 4 := unpackMachine4 6260967497
noncomputable def c4821tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc800f1c03c4f0f103ff30ffc000c030fccc3f0cffc
noncomputable def c4821tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3cf00f3033c33cf000cfc03330fc833feccffb000f
noncomputable def c4821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c4821tl c4821tr
noncomputable def c4821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c4821t⟩
theorem c4821tl_closed : every (GhostNGram.checkLocal c4821M c4821S 2) c4821tl.values = true := by
  decide +kernel
theorem c4821tr_closed : every (GhostNGram.checkLocal c4821M c4821S 2) c4821tr.values = true := by
  decide +kernel
theorem c4821t_closed : every (GhostNGram.checkLocal c4821M c4821S 2) c4821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c4821tl c4821tr (by decide +kernel) c4821tl_closed c4821tr_closed
noncomputable def c4821 : VerifiedNonhalting4 := ⟨c4821M,
  GhostNGram.check_neverHalts c4821M c4821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4821t_closed)⟩
noncomputable def c4822M : Machine 4 := unpackMachine4 6267367497
noncomputable def c4822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc83fecfcbcf10fc8ff2c3c7ffc03c7cfc00c0cfc3ff0cf1
noncomputable def c4822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cfff3fccf033f0cf0f3c00fc03c0333ffbffec0cfc0f
noncomputable def c4822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c4822tl c4822tr
noncomputable def c4822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c4822t⟩
theorem c4822tl_closed : every (GhostNGram.checkLocal c4822M c4822S 1) c4822tl.values = true := by
  decide +kernel
theorem c4822tr_closed : every (GhostNGram.checkLocal c4822M c4822S 1) c4822tr.values = true := by
  decide +kernel
theorem c4822t_closed : every (GhostNGram.checkLocal c4822M c4822S 1) c4822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c4822tl c4822tr (by decide +kernel) c4822tl_closed c4822tr_closed
noncomputable def c4822 : VerifiedNonhalting4 := ⟨c4822M,
  GhostNGram.check_neverHalts c4822M c4822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4822t_closed)⟩
noncomputable def c4823M : Machine 4 := unpackMachine4 6270567497
noncomputable def c4823t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3cf00ff00cc000f0033c03f20cff800f1000c030fc3c3c40033
noncomputable def c4823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c4823t⟩
theorem c4823t_closed : every (GhostNGram.checkLocal c4823M c4823S 2) c4823t.values = true := by
  decide +kernel
noncomputable def c4823 : VerifiedNonhalting4 := ⟨c4823M,
  GhostNGram.check_neverHalts c4823M c4823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4823t_closed)⟩
noncomputable def c4824M : Machine 4 := unpackMachine4 6324967497
noncomputable def c4824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c8cf2c3c7ffc03c40f2cff3cfc0ff3c3c00c0c3c33f0ffc
noncomputable def c4824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f00fc0cfc33f03ccfef3f8ff20fcb3f2ffc8033
noncomputable def c4824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c4824tl c4824tr
noncomputable def c4824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4824t⟩
theorem c4824tl_closed : every (GhostNGram.checkLocal c4824M c4824S 1) c4824tl.values = true := by
  decide +kernel
theorem c4824tr_closed : every (GhostNGram.checkLocal c4824M c4824S 1) c4824tr.values = true := by
  decide +kernel
theorem c4824t_closed : every (GhostNGram.checkLocal c4824M c4824S 1) c4824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c4824tl c4824tr (by decide +kernel) c4824tl_closed c4824tr_closed
noncomputable def c4824 : VerifiedNonhalting4 := ⟨c4824M,
  GhostNGram.check_neverHalts c4824M c4824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4824t_closed)⟩
noncomputable def c4825M : Machine 4 := unpackMachine4 7774567497
noncomputable def c4825tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3f000f10c0f03c3c0c3f3cf30f0fc00c30000c3c030f30c3cff0
noncomputable def c4825tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3cff0f3fc0cf00f3f03c3fce3c00c03f23f3c4fff10cf38fc03
noncomputable def c4825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c4825tl c4825tr
noncomputable def c4825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c4825t⟩
theorem c4825tl_closed : every (GhostNGram.checkLocal c4825M c4825S 2) c4825tl.values = true := by
  decide +kernel
theorem c4825tr_closed : every (GhostNGram.checkLocal c4825M c4825S 2) c4825tr.values = true := by
  decide +kernel
theorem c4825t_closed : every (GhostNGram.checkLocal c4825M c4825S 2) c4825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c4825tl c4825tr (by decide +kernel) c4825tl_closed c4825tr_closed
noncomputable def c4825 : VerifiedNonhalting4 := ⟨c4825M,
  GhostNGram.check_neverHalts c4825M c4825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4825t_closed)⟩
noncomputable def c4826M : Machine 4 := unpackMachine4 7806567497
noncomputable def c4826tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43c3c0c3f03cfcf0fc3cff0000c3c03003cc0303c
noncomputable def c4826tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cff033c03cff0f0cff83ffe033c4fff100fc8f003
noncomputable def c4826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61681) c4826tl c4826tr
noncomputable def c4826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c4826t⟩
theorem c4826tl_closed : every (GhostNGram.checkLocal c4826M c4826S 2) c4826tl.values = true := by
  decide +kernel
theorem c4826tr_closed : every (GhostNGram.checkLocal c4826M c4826S 2) c4826tr.values = true := by
  decide +kernel
theorem c4826t_closed : every (GhostNGram.checkLocal c4826M c4826S 2) c4826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61681) c4826tl c4826tr (by decide +kernel) c4826tl_closed c4826tr_closed
noncomputable def c4826 : VerifiedNonhalting4 := ⟨c4826M,
  GhostNGram.check_neverHalts c4826M c4826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4826t_closed)⟩
noncomputable def c4827M : Machine 4 := unpackMachine4 7809767497
noncomputable def c4827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03ccf2f3c83f233f303100c0c3cf0f00f1
noncomputable def c4827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4827t⟩
theorem c4827t_closed : every (GhostNGram.checkLocal c4827M c4827S 1) c4827t.values = true := by
  decide +kernel
noncomputable def c4827 : VerifiedNonhalting4 := ⟨c4827M,
  GhostNGram.check_neverHalts c4827M c4827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4827t_closed)⟩
noncomputable def c4828M : Machine 4 := unpackMachine4 7873775497
noncomputable def c4828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f133f3cfc03c4c3c00c0c3000f3c3c
noncomputable def c4828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffc8c03f00f3f2c3370320fc8ff2
noncomputable def c4828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4828tl c4828tr
noncomputable def c4828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4828t⟩
theorem c4828tl_closed : every (GhostNGram.checkLocal c4828M c4828S 1) c4828tl.values = true := by
  decide +kernel
theorem c4828tr_closed : every (GhostNGram.checkLocal c4828M c4828S 1) c4828tr.values = true := by
  decide +kernel
theorem c4828t_closed : every (GhostNGram.checkLocal c4828M c4828S 1) c4828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4828tl c4828tr (by decide +kernel) c4828tl_closed c4828tr_closed
noncomputable def c4828 : VerifiedNonhalting4 := ⟨c4828M,
  GhostNGram.check_neverHalts c4828M c4828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4828t_closed)⟩
noncomputable def c4829M : Machine 4 := unpackMachine4 7873783497
noncomputable def c4829tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3403103c70f1f0f0cfc00c0c3030f3cfc
noncomputable def c4829tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cff2ffcbc03c3c83f2c33703203cb3f2
noncomputable def c4829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4829tl c4829tr
noncomputable def c4829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4829t⟩
theorem c4829tl_closed : every (GhostNGram.checkLocal c4829M c4829S 1) c4829tl.values = true := by
  decide +kernel
theorem c4829tr_closed : every (GhostNGram.checkLocal c4829M c4829S 1) c4829tr.values = true := by
  decide +kernel
theorem c4829t_closed : every (GhostNGram.checkLocal c4829M c4829S 1) c4829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4829tl c4829tr (by decide +kernel) c4829tl_closed c4829tr_closed
noncomputable def c4829 : VerifiedNonhalting4 := ⟨c4829M,
  GhostNGram.check_neverHalts c4829M c4829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4829t_closed)⟩
noncomputable def c4830M : Machine 4 := unpackMachine4 7873839497
noncomputable def c4830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cdc0c80f1c3c40cdf0f0cfc00c0c3030f3cfc
noncomputable def c4830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f03f03c303cc0cf033fcbff2c3c83f2cfcbc03
noncomputable def c4830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4830tl c4830tr
noncomputable def c4830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4830t⟩
theorem c4830tl_closed : every (GhostNGram.checkLocal c4830M c4830S 1) c4830tl.values = true := by
  decide +kernel
theorem c4830tr_closed : every (GhostNGram.checkLocal c4830M c4830S 1) c4830tr.values = true := by
  decide +kernel
theorem c4830t_closed : every (GhostNGram.checkLocal c4830M c4830S 1) c4830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4830tl c4830tr (by decide +kernel) c4830tl_closed c4830tr_closed
noncomputable def c4830 : VerifiedNonhalting4 := ⟨c4830M,
  GhostNGram.check_neverHalts c4830M c4830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4830t_closed)⟩
noncomputable def c4831M : Machine 4 := unpackMachine4 7873855497
noncomputable def c4831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7cfc03c7c3c00c0c3030f0cfc
noncomputable def c4831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fff2f00f3f2c3f70320fc8ff2
noncomputable def c4831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4831tl c4831tr
noncomputable def c4831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4831t⟩
theorem c4831tl_closed : every (GhostNGram.checkLocal c4831M c4831S 1) c4831tl.values = true := by
  decide +kernel
theorem c4831tr_closed : every (GhostNGram.checkLocal c4831M c4831S 1) c4831tr.values = true := by
  decide +kernel
theorem c4831t_closed : every (GhostNGram.checkLocal c4831M c4831S 1) c4831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4831tl c4831tr (by decide +kernel) c4831tl_closed c4831tr_closed
noncomputable def c4831 : VerifiedNonhalting4 := ⟨c4831M,
  GhostNGram.check_neverHalts c4831M c4831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4831t_closed)⟩
noncomputable def c4832M : Machine 4 := unpackMachine4 7873879497
noncomputable def c4832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4cfcf3f00f1c0f0c3c00c0c3000f3c3c
noncomputable def c4832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cc03f00cc0fcfc8ff2c3f70320fcbff2
noncomputable def c4832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4832tl c4832tr
noncomputable def c4832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4832t⟩
theorem c4832tl_closed : every (GhostNGram.checkLocal c4832M c4832S 1) c4832tl.values = true := by
  decide +kernel
theorem c4832tr_closed : every (GhostNGram.checkLocal c4832M c4832S 1) c4832tr.values = true := by
  decide +kernel
theorem c4832t_closed : every (GhostNGram.checkLocal c4832M c4832S 1) c4832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4832tl c4832tr (by decide +kernel) c4832tl_closed c4832tr_closed
noncomputable def c4832 : VerifiedNonhalting4 := ⟨c4832M,
  GhostNGram.check_neverHalts c4832M c4832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4832t_closed)⟩
noncomputable def c4833M : Machine 4 := unpackMachine4 7873911497
noncomputable def c4833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7cfc03c7c3c00c0c3030f0cfc
noncomputable def c4833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fff2f00f3f2c3f70320fc8ff2
noncomputable def c4833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4833tl c4833tr
noncomputable def c4833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4833t⟩
theorem c4833tl_closed : every (GhostNGram.checkLocal c4833M c4833S 1) c4833tl.values = true := by
  decide +kernel
theorem c4833tr_closed : every (GhostNGram.checkLocal c4833M c4833S 1) c4833tr.values = true := by
  decide +kernel
theorem c4833t_closed : every (GhostNGram.checkLocal c4833M c4833S 1) c4833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4833tl c4833tr (by decide +kernel) c4833tl_closed c4833tr_closed
noncomputable def c4833 : VerifiedNonhalting4 := ⟨c4833M,
  GhostNGram.check_neverHalts c4833M c4833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4833t_closed)⟩
noncomputable def c4834M : Machine 4 := unpackMachine4 7937767497
noncomputable def c4834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fc00fc03ffcb3f23fc8003c3c7cfc03c7c3c00c0c3c33f03f2
noncomputable def c4834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4834t⟩
theorem c4834t_closed : every (GhostNGram.checkLocal c4834M c4834S 1) c4834t.values = true := by
  decide +kernel
noncomputable def c4834 : VerifiedNonhalting4 := ⟨c4834M,
  GhostNGram.check_neverHalts c4834M c4834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4834t_closed)⟩
noncomputable def c4835M : Machine 4 := unpackMachine4 8129815497
noncomputable def c4835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03cc0d0fc8c0333f00f100c003c30f000d
noncomputable def c4835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4835t⟩
theorem c4835t_closed : every (GhostNGram.checkLocal c4835M c4835S 1) c4835t.values = true := by
  decide +kernel
noncomputable def c4835 : VerifiedNonhalting4 := ⟨c4835M,
  GhostNGram.check_neverHalts c4835M c4835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4835t_closed)⟩
noncomputable def c4836M : Machine 4 := unpackMachine4 8129823497
noncomputable def c4836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03cc0d03c83f200c40f100c0c3c33f000d
noncomputable def c4836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4836t⟩
theorem c4836t_closed : every (GhostNGram.checkLocal c4836M c4836S 1) c4836t.values = true := by
  decide +kernel
noncomputable def c4836 : VerifiedNonhalting4 := ⟨c4836M,
  GhostNGram.check_neverHalts c4836M c4836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4836t_closed)⟩
noncomputable def c4837M : Machine 4 := unpackMachine4 8129839497
noncomputable def c4837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0fcbc03003c0f100c0c3c33f0c0d
noncomputable def c4837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4837t⟩
theorem c4837t_closed : every (GhostNGram.checkLocal c4837M c4837S 1) c4837t.values = true := by
  decide +kernel
noncomputable def c4837 : VerifiedNonhalting4 := ⟨c4837M,
  GhostNGram.check_neverHalts c4837M c4837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4837t_closed)⟩
noncomputable def c4838M : Machine 4 := unpackMachine4 8129895497
noncomputable def c4838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3d3cf43f13ff00f100f4f3c03f003c00c00f030f0cfc
noncomputable def c4838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3fcc3ff0cf03300fc03fc0cc0f
noncomputable def c4838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4838tl c4838tr
noncomputable def c4838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4838t⟩
theorem c4838tl_closed : every (GhostNGram.checkLocal c4838M c4838S 1) c4838tl.values = true := by
  decide +kernel
theorem c4838tr_closed : every (GhostNGram.checkLocal c4838M c4838S 1) c4838tr.values = true := by
  decide +kernel
theorem c4838t_closed : every (GhostNGram.checkLocal c4838M c4838S 1) c4838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4838tl c4838tr (by decide +kernel) c4838tl_closed c4838tr_closed
noncomputable def c4838 : VerifiedNonhalting4 := ⟨c4838M,
  GhostNGram.check_neverHalts c4838M c4838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4838t_closed)⟩
noncomputable def c4839M : Machine 4 := unpackMachine4 8129903497
noncomputable def c4839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d03c43f130f4cfc00c0c3c3cf0ffc
noncomputable def c4839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcc30fcbc03fc0ffc3
noncomputable def c4839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4839tl c4839tr
noncomputable def c4839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4839t⟩
theorem c4839tl_closed : every (GhostNGram.checkLocal c4839M c4839S 1) c4839tl.values = true := by
  decide +kernel
theorem c4839tr_closed : every (GhostNGram.checkLocal c4839M c4839S 1) c4839tr.values = true := by
  decide +kernel
theorem c4839t_closed : every (GhostNGram.checkLocal c4839M c4839S 1) c4839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4839tl c4839tr (by decide +kernel) c4839tl_closed c4839tr_closed
noncomputable def c4839 : VerifiedNonhalting4 := ⟨c4839M,
  GhostNGram.check_neverHalts c4839M c4839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4839t_closed)⟩
noncomputable def c4840M : Machine 4 := unpackMachine4 8129919497
noncomputable def c4840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3c0cff00ff03f03c0f130f4c3c00c033033f03f2
noncomputable def c4840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4840t⟩
theorem c4840t_closed : every (GhostNGram.checkLocal c4840M c4840S 1) c4840t.values = true := by
  decide +kernel
noncomputable def c4840 : VerifiedNonhalting4 := ⟨c4840M,
  GhostNGram.check_neverHalts c4840M c4840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4840t_closed)⟩
noncomputable def c4841M : Machine 4 := unpackMachine4 8212967497
noncomputable def c4841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03c00e3038c0333f00f100c003c30f03f2
noncomputable def c4841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4841t⟩
theorem c4841t_closed : every (GhostNGram.checkLocal c4841M c4841S 1) c4841t.values = true := by
  decide +kernel
noncomputable def c4841 : VerifiedNonhalting4 := ⟨c4841M,
  GhostNGram.check_neverHalts c4841M c4841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4841t_closed)⟩
noncomputable def c4842M : Machine 4 := unpackMachine4 8222567497
noncomputable def c4842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f303bc03003c0f100c0c3c33f03f2
noncomputable def c4842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4842t⟩
theorem c4842t_closed : every (GhostNGram.checkLocal c4842M c4842S 1) c4842t.values = true := by
  decide +kernel
noncomputable def c4842 : VerifiedNonhalting4 := ⟨c4842M,
  GhostNGram.check_neverHalts c4842M c4842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4842t_closed)⟩
noncomputable def c4843M : Machine 4 := unpackMachine4 8244967497
noncomputable def c4843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e30f83f13ff00f10fc8f3c03f003c00c00f030f0cfc
noncomputable def c4843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcff03cf0ffc3fcc3ff0cf03300fc03fc0cc0f
noncomputable def c4843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c4843tl c4843tr
noncomputable def c4843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4843t⟩
theorem c4843tl_closed : every (GhostNGram.checkLocal c4843M c4843S 1) c4843tl.values = true := by
  decide +kernel
theorem c4843tr_closed : every (GhostNGram.checkLocal c4843M c4843S 1) c4843tr.values = true := by
  decide +kernel
theorem c4843t_closed : every (GhostNGram.checkLocal c4843M c4843S 1) c4843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c4843tl c4843tr (by decide +kernel) c4843tl_closed c4843tr_closed
noncomputable def c4843 : VerifiedNonhalting4 := ⟨c4843M,
  GhostNGram.check_neverHalts c4843M c4843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4843t_closed)⟩
noncomputable def c4844M : Machine 4 := unpackMachine4 8254567497
noncomputable def c4844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3c0cff00ff03f03c0f10fc8c3c00c033033f0c3e
noncomputable def c4844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4844t⟩
theorem c4844t_closed : every (GhostNGram.checkLocal c4844M c4844S 1) c4844t.values = true := by
  decide +kernel
noncomputable def c4844 : VerifiedNonhalting4 := ⟨c4844M,
  GhostNGram.check_neverHalts c4844M c4844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4844t_closed)⟩
noncomputable def c4845M : Machine 4 := unpackMachine4 8257767497
noncomputable def c4845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc03f00c00f33f00f100c003c30f03f2
noncomputable def c4845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4845t⟩
theorem c4845t_closed : every (GhostNGram.checkLocal c4845M c4845S 1) c4845t.values = true := by
  decide +kernel
noncomputable def c4845 : VerifiedNonhalting4 := ⟨c4845M,
  GhostNGram.check_neverHalts c4845M c4845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4845t_closed)⟩
noncomputable def c4846M : Machine 4 := unpackMachine4 8385799497
noncomputable def c4846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003f00f0fc8ccdf337c3303c7c3c33f3c3000c0c3030f00cd
noncomputable def c4846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4846t⟩
theorem c4846t_closed : every (GhostNGram.checkLocal c4846M c4846S 1) c4846t.values = true := by
  decide +kernel
noncomputable def c4846 : VerifiedNonhalting4 := ⟨c4846M,
  GhostNGram.check_neverHalts c4846M c4846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4846t_closed)⟩
noncomputable def c4847M : Machine 4 := unpackMachine4 8385815497
noncomputable def c4847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3cc3f23337ccdf0cccfc3cf3f3cf0f0030f0c0c3c0cf00f1
noncomputable def c4847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4847t⟩
theorem c4847t_closed : every (GhostNGram.checkLocal c4847M c4847S 1) c4847t.values = true := by
  decide +kernel
noncomputable def c4847 : VerifiedNonhalting4 := ⟨c4847M,
  GhostNGram.check_neverHalts c4847M c4847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4847t_closed)⟩
noncomputable def c4848M : Machine 4 := unpackMachine4 8385823497
noncomputable def c4848tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c4848tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f10037ffc33f3cfc3ff0031
noncomputable def c4848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c4848tll c4848tlr
noncomputable def c4848trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8fcdff34ccd0c34f0dfc37ccd
noncomputable def c4848trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff3f0cff33f3cfc0f
noncomputable def c4848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4848trl c4848trr
noncomputable def c4848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c4848tl c4848tr
noncomputable def c4848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4848t⟩
theorem c4848tll_closed : every (GhostNGram.checkLocal c4848M c4848S 1) c4848tll.values = true := by
  decide +kernel
theorem c4848tlr_closed : every (GhostNGram.checkLocal c4848M c4848S 1) c4848tlr.values = true := by
  decide +kernel
theorem c4848tl_closed : every (GhostNGram.checkLocal c4848M c4848S 1) c4848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c4848tll c4848tlr (by decide +kernel) c4848tll_closed c4848tlr_closed
theorem c4848trl_closed : every (GhostNGram.checkLocal c4848M c4848S 1) c4848trl.values = true := by
  decide +kernel
theorem c4848trr_closed : every (GhostNGram.checkLocal c4848M c4848S 1) c4848trr.values = true := by
  decide +kernel
theorem c4848tr_closed : every (GhostNGram.checkLocal c4848M c4848S 1) c4848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4848trl c4848trr (by decide +kernel) c4848trl_closed c4848trr_closed
theorem c4848t_closed : every (GhostNGram.checkLocal c4848M c4848S 1) c4848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c4848tl c4848tr (by decide +kernel) c4848tl_closed c4848tr_closed
noncomputable def c4848 : VerifiedNonhalting4 := ⟨c4848M,
  GhostNGram.check_neverHalts c4848M c4848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4848t_closed)⟩
noncomputable def c4849M : Machine 4 := unpackMachine4 8385839497
noncomputable def c4849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3337ffc03c7cfcfcf0cfc3ff3c3c00f0c3cf3c0030f0c3f30ffc0f3c
noncomputable def c4849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccf0c3fff3f03cf0ffccfc333ccc3f23f37fcd30cfcf3
noncomputable def c4849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c4849tl c4849tr
noncomputable def c4849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4849t⟩
theorem c4849tl_closed : every (GhostNGram.checkLocal c4849M c4849S 1) c4849tl.values = true := by
  decide +kernel
theorem c4849tr_closed : every (GhostNGram.checkLocal c4849M c4849S 1) c4849tr.values = true := by
  decide +kernel
theorem c4849t_closed : every (GhostNGram.checkLocal c4849M c4849S 1) c4849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c4849tl c4849tr (by decide +kernel) c4849tl_closed c4849tr_closed
noncomputable def c4849 : VerifiedNonhalting4 := ⟨c4849M,
  GhostNGram.check_neverHalts c4849M c4849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4849t_closed)⟩
noncomputable def c4850M : Machine 4 := unpackMachine4 8385895497
noncomputable def c4850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff3f3c33f03fcf0f033c00c3c3030f0f3c
noncomputable def c4850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcf3f03cccf0fcbc3303c4cfdf3f4cf3
noncomputable def c4850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c4850tl c4850tr
noncomputable def c4850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4850t⟩
theorem c4850tl_closed : every (GhostNGram.checkLocal c4850M c4850S 1) c4850tl.values = true := by
  decide +kernel
theorem c4850tr_closed : every (GhostNGram.checkLocal c4850M c4850S 1) c4850tr.values = true := by
  decide +kernel
theorem c4850t_closed : every (GhostNGram.checkLocal c4850M c4850S 1) c4850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c4850tl c4850tr (by decide +kernel) c4850tl_closed c4850tr_closed
noncomputable def c4850 : VerifiedNonhalting4 := ⟨c4850M,
  GhostNGram.check_neverHalts c4850M c4850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4850t_closed)⟩
noncomputable def c4851M : Machine 4 := unpackMachine4 8385903497
noncomputable def c4851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f1f3f0ffcfff0f3cfcf0c3c00c3c30f0f0cfc
noncomputable def c4851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fcf3ffcfc0ffff43f2f3f43fd3ff7c33
noncomputable def c4851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4851tl c4851tr
noncomputable def c4851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c4851t⟩
theorem c4851tl_closed : every (GhostNGram.checkLocal c4851M c4851S 1) c4851tl.values = true := by
  decide +kernel
theorem c4851tr_closed : every (GhostNGram.checkLocal c4851M c4851S 1) c4851tr.values = true := by
  decide +kernel
theorem c4851t_closed : every (GhostNGram.checkLocal c4851M c4851S 1) c4851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4851tl c4851tr (by decide +kernel) c4851tl_closed c4851tr_closed
noncomputable def c4851 : VerifiedNonhalting4 := ⟨c4851M,
  GhostNGram.check_neverHalts c4851M c4851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4851t_closed)⟩
noncomputable def c4852M : Machine 4 := unpackMachine4 8385919497
noncomputable def c4852tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4ffcfff0cfc3cf3f3cf3f3c3cffc0c3cfcc0030f0c0330f3c033c
noncomputable def c4852tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3ff0fffcfc0ff33fcf3fccccf30fcbcfd3ff7ffdf0ccff3
noncomputable def c4852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4852tl c4852tr
noncomputable def c4852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4852t⟩
theorem c4852tl_closed : every (GhostNGram.checkLocal c4852M c4852S 1) c4852tl.values = true := by
  decide +kernel
theorem c4852tr_closed : every (GhostNGram.checkLocal c4852M c4852S 1) c4852tr.values = true := by
  decide +kernel
theorem c4852t_closed : every (GhostNGram.checkLocal c4852M c4852S 1) c4852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4852tl c4852tr (by decide +kernel) c4852tl_closed c4852tr_closed
noncomputable def c4852 : VerifiedNonhalting4 := ⟨c4852M,
  GhostNGram.check_neverHalts c4852M c4852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4852t_closed)⟩
noncomputable def c4853M : Machine 4 := unpackMachine4 8452967497
noncomputable def c4853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f3f3c3103c7c3c00c303c30f0cfc
noncomputable def c4853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc33f0ccccecfc8ff2ffcbcce
noncomputable def c4853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4853tl c4853tr
noncomputable def c4853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4853t⟩
theorem c4853tl_closed : every (GhostNGram.checkLocal c4853M c4853S 1) c4853tl.values = true := by
  decide +kernel
theorem c4853tr_closed : every (GhostNGram.checkLocal c4853M c4853S 1) c4853tr.values = true := by
  decide +kernel
theorem c4853t_closed : every (GhostNGram.checkLocal c4853M c4853S 1) c4853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4853tl c4853tr (by decide +kernel) c4853tl_closed c4853tr_closed
noncomputable def c4853 : VerifiedNonhalting4 := ⟨c4853M,
  GhostNGram.check_neverHalts c4853M c4853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4853t_closed)⟩
noncomputable def c4854M : Machine 4 := unpackMachine4 8478567497
noncomputable def c4854tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfccc43cfcfc0c7fc31030f03c3c000c00c300c0f030fc
noncomputable def c4854tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff13cfc7f3f13ffc4fcf1003c4f0f1fc3c7fcf1
noncomputable def c4854tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261937) c4854tll c4854tlr
noncomputable def c4854trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33333ff38f0333f0ccf3ce3c338fcce0cf383fce
noncomputable def c4854trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0f3cc3c0f0f0fc3cfc0f0fcccff333c03c330f
noncomputable def c4854tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62259) c4854trl c4854trr
noncomputable def c4854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c4854tl c4854tr
noncomputable def c4854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c4854t⟩
theorem c4854tll_closed : every (GhostNGram.checkLocal c4854M c4854S 2) c4854tll.values = true := by
  decide +kernel
theorem c4854tlr_closed : every (GhostNGram.checkLocal c4854M c4854S 2) c4854tlr.values = true := by
  decide +kernel
theorem c4854tl_closed : every (GhostNGram.checkLocal c4854M c4854S 2) c4854tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261937) c4854tll c4854tlr (by decide +kernel) c4854tll_closed c4854tlr_closed
theorem c4854trl_closed : every (GhostNGram.checkLocal c4854M c4854S 2) c4854trl.values = true := by
  decide +kernel
theorem c4854trr_closed : every (GhostNGram.checkLocal c4854M c4854S 2) c4854trr.values = true := by
  decide +kernel
theorem c4854tr_closed : every (GhostNGram.checkLocal c4854M c4854S 2) c4854tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62259) c4854trl c4854trr (by decide +kernel) c4854trl_closed c4854trr_closed
theorem c4854t_closed : every (GhostNGram.checkLocal c4854M c4854S 2) c4854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c4854tl c4854tr (by decide +kernel) c4854tl_closed c4854tr_closed
noncomputable def c4854 : VerifiedNonhalting4 := ⟨c4854M,
  GhostNGram.check_neverHalts c4854M c4854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4854t_closed)⟩
noncomputable def c4855M : Machine 4 := unpackMachine4 8484967497
noncomputable def c4855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03c3f233fbcfe33f3c3100c0c3cf0f00f1
noncomputable def c4855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4855t⟩
theorem c4855t_closed : every (GhostNGram.checkLocal c4855M c4855S 1) c4855t.values = true := by
  decide +kernel
noncomputable def c4855 : VerifiedNonhalting4 := ⟨c4855M,
  GhostNGram.check_neverHalts c4855M c4855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4855t_closed)⟩
noncomputable def c4856M : Machine 4 := unpackMachine4 8494567497
noncomputable def c4856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03c3f233fbcfe33f3c3100c0c3cf0f00f1
noncomputable def c4856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4856t⟩
theorem c4856t_closed : every (GhostNGram.checkLocal c4856M c4856S 1) c4856t.values = true := by
  decide +kernel
noncomputable def c4856 : VerifiedNonhalting4 := ⟨c4856M,
  GhostNGram.check_neverHalts c4856M c4856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4856t_closed)⟩
noncomputable def c4857M : Machine 4 := unpackMachine4 8513775497
noncomputable def c4857tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f133f3cfc03c4c3c00c3c30c0f3c3c
noncomputable def c4857tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffc8c33f0cf3f2f337c320fc8ff2
noncomputable def c4857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4857tl c4857tr
noncomputable def c4857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4857t⟩
theorem c4857tl_closed : every (GhostNGram.checkLocal c4857M c4857S 1) c4857tl.values = true := by
  decide +kernel
theorem c4857tr_closed : every (GhostNGram.checkLocal c4857M c4857S 1) c4857tr.values = true := by
  decide +kernel
theorem c4857t_closed : every (GhostNGram.checkLocal c4857M c4857S 1) c4857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4857tl c4857tr (by decide +kernel) c4857tl_closed c4857tr_closed
noncomputable def c4857 : VerifiedNonhalting4 := ⟨c4857M,
  GhostNGram.check_neverHalts c4857M c4857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4857t_closed)⟩
noncomputable def c4858M : Machine 4 := unpackMachine4 8513783497
noncomputable def c4858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03403103c70f1f0f0cfc00c3c3030f3cfc
noncomputable def c4858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cff2ffcbc33c3c83f2f337c3203cb3f2
noncomputable def c4858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4858tl c4858tr
noncomputable def c4858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4858t⟩
theorem c4858tl_closed : every (GhostNGram.checkLocal c4858M c4858S 1) c4858tl.values = true := by
  decide +kernel
theorem c4858tr_closed : every (GhostNGram.checkLocal c4858M c4858S 1) c4858tr.values = true := by
  decide +kernel
theorem c4858t_closed : every (GhostNGram.checkLocal c4858M c4858S 1) c4858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4858tl c4858tr (by decide +kernel) c4858tl_closed c4858tr_closed
noncomputable def c4858 : VerifiedNonhalting4 := ⟨c4858M,
  GhostNGram.check_neverHalts c4858M c4858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4858t_closed)⟩
noncomputable def c4859M : Machine 4 := unpackMachine4 8513799497
noncomputable def c4859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00fc03c3f2f337c32f0cc0cd33f00f130f003030c3c30f0f0ccd
noncomputable def c4859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4859t⟩
theorem c4859t_closed : every (GhostNGram.checkLocal c4859M c4859S 1) c4859t.values = true := by
  decide +kernel
noncomputable def c4859 : VerifiedNonhalting4 := ⟨c4859M,
  GhostNGram.check_neverHalts c4859M c4859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4859t_closed)⟩
noncomputable def c4860M : Machine 4 := unpackMachine4 8513823497
noncomputable def c4860tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x16c32c740038ed862d0000000ca0400061962813af6000ec7400380085bc7d6601da3800038003794000000006017b38000180000f8659e51f59da368e0
noncomputable def c4860tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d6000368c077db0cadb3bea3b626c8efac6d89b201de000103cebd800038200000194e08077da36c553bea3b46d34efac6d1b4d01d601db1b400032c5382
noncomputable def c4860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1013810749) c4860tl c4860tr
noncomputable def c4860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x236c0ed8b46d865803b46d11da36c300018000), (unpackWindows 6 3 5 0xebd9df501de03ac0038000), c4860t⟩
theorem c4860tl_closed : every (GhostNGram.checkLocal c4860M c4860S 2) c4860tl.values = true := by
  decide +kernel
theorem c4860tr_closed : every (GhostNGram.checkLocal c4860M c4860S 2) c4860tr.values = true := by
  decide +kernel
theorem c4860t_closed : every (GhostNGram.checkLocal c4860M c4860S 2) c4860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1013810749) c4860tl c4860tr (by decide +kernel) c4860tl_closed c4860tr_closed
noncomputable def c4860 : VerifiedNonhalting4 := ⟨c4860M,
  GhostNGram.check_neverHalts c4860M c4860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4860t_closed)⟩
noncomputable def c4861M : Machine 4 := unpackMachine4 8513839497
noncomputable def c4861tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c337f0cdff0f030fc003c40c3c0f0f0303c000c3f030fc0f0fc3c
noncomputable def c4861tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc3ff30ffccccf00f0cc3ff0330cccc03f23c3cbf0f23c0ccf333
noncomputable def c4861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c4861tl c4861tr
noncomputable def c4861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c4861t⟩
theorem c4861tl_closed : every (GhostNGram.checkLocal c4861M c4861S 2) c4861tl.values = true := by
  decide +kernel
theorem c4861tr_closed : every (GhostNGram.checkLocal c4861M c4861S 2) c4861tr.values = true := by
  decide +kernel
theorem c4861t_closed : every (GhostNGram.checkLocal c4861M c4861S 2) c4861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c4861tl c4861tr (by decide +kernel) c4861tl_closed c4861tr_closed
noncomputable def c4861 : VerifiedNonhalting4 := ⟨c4861M,
  GhostNGram.check_neverHalts c4861M c4861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4861t_closed)⟩
noncomputable def c4862M : Machine 4 := unpackMachine4 8513855497
noncomputable def c4862t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0ff3f7c320fc8cfc03c4c3c00c3c30f0f0cfd
noncomputable def c4862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4862t⟩
theorem c4862t_closed : every (GhostNGram.checkLocal c4862M c4862S 1) c4862t.values = true := by
  decide +kernel
noncomputable def c4862 : VerifiedNonhalting4 := ⟨c4862M,
  GhostNGram.check_neverHalts c4862M c4862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4862t_closed)⟩
noncomputable def c4863M : Machine 4 := unpackMachine4 8513879497
noncomputable def c4863t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0ff3f7c320fc8cfc03c4c3c00c3c30f0f0cfd
noncomputable def c4863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4863t⟩
theorem c4863t_closed : every (GhostNGram.checkLocal c4863M c4863S 1) c4863t.values = true := by
  decide +kernel
noncomputable def c4863 : VerifiedNonhalting4 := ⟨c4863M,
  GhostNGram.check_neverHalts c4863M c4863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4863t_closed)⟩
noncomputable def c4864M : Machine 4 := unpackMachine4 8769799497
noncomputable def c4864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03fc0f0fcbc33003c0f10334c3c00c0c3033f0ccd
noncomputable def c4864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4864t⟩
theorem c4864t_closed : every (GhostNGram.checkLocal c4864M c4864S 1) c4864t.values = true := by
  decide +kernel
noncomputable def c4864 : VerifiedNonhalting4 := ⟨c4864M,
  GhostNGram.check_neverHalts c4864M c4864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4864t_closed)⟩
noncomputable def c4865M : Machine 4 := unpackMachine4 8769815497
noncomputable def c4865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd3f34ffc03c4ccd0cf0f3c00c033030f0cfc
noncomputable def c4865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccff3ccff3f0cff3333cfff3
noncomputable def c4865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4865tl c4865tr
noncomputable def c4865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4865t⟩
theorem c4865tl_closed : every (GhostNGram.checkLocal c4865M c4865S 1) c4865tl.values = true := by
  decide +kernel
theorem c4865tr_closed : every (GhostNGram.checkLocal c4865M c4865S 1) c4865tr.values = true := by
  decide +kernel
theorem c4865t_closed : every (GhostNGram.checkLocal c4865M c4865S 1) c4865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4865tl c4865tr (by decide +kernel) c4865tl_closed c4865tr_closed
noncomputable def c4865 : VerifiedNonhalting4 := ⟨c4865M,
  GhostNGram.check_neverHalts c4865M c4865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4865t_closed)⟩
noncomputable def c4866M : Machine 4 := unpackMachine4 8769823497
noncomputable def c4866tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccd33f0ffc00c0c3c3cf0031
noncomputable def c4866tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33fcf30fcbc33fccfff3
noncomputable def c4866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4866tl c4866tr
noncomputable def c4866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4866t⟩
theorem c4866tl_closed : every (GhostNGram.checkLocal c4866M c4866S 1) c4866tl.values = true := by
  decide +kernel
theorem c4866tr_closed : every (GhostNGram.checkLocal c4866M c4866S 1) c4866tr.values = true := by
  decide +kernel
theorem c4866t_closed : every (GhostNGram.checkLocal c4866M c4866S 1) c4866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4866tl c4866tr (by decide +kernel) c4866tl_closed c4866tr_closed
noncomputable def c4866 : VerifiedNonhalting4 := ⟨c4866M,
  GhostNGram.check_neverHalts c4866M c4866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4866t_closed)⟩
noncomputable def c4867M : Machine 4 := unpackMachine4 8769839497
noncomputable def c4867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffc3fc33fccfc0f03c4ccd00c0c3c33f03f2
noncomputable def c4867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4867t⟩
theorem c4867t_closed : every (GhostNGram.checkLocal c4867M c4867S 1) c4867t.values = true := by
  decide +kernel
noncomputable def c4867 : VerifiedNonhalting4 := ⟨c4867M,
  GhostNGram.check_neverHalts c4867M c4867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4867t_closed)⟩
noncomputable def c4868M : Machine 4 := unpackMachine4 8769895497
noncomputable def c4868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f43fd3ff00f10fc4f3c33f0c3c00c03f00cf03fc
noncomputable def c4868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccff3ccff30fcbc3333cfff3
noncomputable def c4868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c4868tl c4868tr
noncomputable def c4868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4868t⟩
theorem c4868tl_closed : every (GhostNGram.checkLocal c4868M c4868S 1) c4868tl.values = true := by
  decide +kernel
theorem c4868tr_closed : every (GhostNGram.checkLocal c4868M c4868S 1) c4868tr.values = true := by
  decide +kernel
theorem c4868t_closed : every (GhostNGram.checkLocal c4868M c4868S 1) c4868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c4868tl c4868tr (by decide +kernel) c4868tl_closed c4868tr_closed
noncomputable def c4868 : VerifiedNonhalting4 := ⟨c4868M,
  GhostNGram.check_neverHalts c4868M c4868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4868t_closed)⟩
noncomputable def c4869M : Machine 4 := unpackMachine4 8769903497
noncomputable def c4869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc4cfc00c0c3c3cf0ffc
noncomputable def c4869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33fcf33ff43f2f0cfff3
noncomputable def c4869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c4869tl c4869tr
noncomputable def c4869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4869t⟩
theorem c4869tl_closed : every (GhostNGram.checkLocal c4869M c4869S 1) c4869tl.values = true := by
  decide +kernel
theorem c4869tr_closed : every (GhostNGram.checkLocal c4869M c4869S 1) c4869tr.values = true := by
  decide +kernel
theorem c4869t_closed : every (GhostNGram.checkLocal c4869M c4869S 1) c4869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c4869tl c4869tr (by decide +kernel) c4869tl_closed c4869tr_closed
noncomputable def c4869 : VerifiedNonhalting4 := ⟨c4869M,
  GhostNGram.check_neverHalts c4869M c4869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4869t_closed)⟩
noncomputable def c4870M : Machine 4 := unpackMachine4 8769919497
noncomputable def c4870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd3ff00f133f4f3c00c033030f0cfc
noncomputable def c4870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3fccf0f3fff3f0cff33f3cfc0f
noncomputable def c4870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4870tl c4870tr
noncomputable def c4870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4870t⟩
theorem c4870tl_closed : every (GhostNGram.checkLocal c4870M c4870S 1) c4870tl.values = true := by
  decide +kernel
theorem c4870tr_closed : every (GhostNGram.checkLocal c4870M c4870S 1) c4870tr.values = true := by
  decide +kernel
theorem c4870t_closed : every (GhostNGram.checkLocal c4870M c4870S 1) c4870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4870tl c4870tr (by decide +kernel) c4870tl_closed c4870tr_closed
noncomputable def c4870 : VerifiedNonhalting4 := ⟨c4870M,
  GhostNGram.check_neverHalts c4870M c4870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4870t_closed)⟩
noncomputable def c4871M : Machine 4 := unpackMachine4 8852967497
noncomputable def c4871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcce0f38ffc03c43f20cf0f3c00c033030f0cfc
noncomputable def c4871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccff3ccff3f0cff3333cfff3
noncomputable def c4871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c4871tl c4871tr
noncomputable def c4871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4871t⟩
theorem c4871tl_closed : every (GhostNGram.checkLocal c4871M c4871S 1) c4871tl.values = true := by
  decide +kernel
theorem c4871tr_closed : every (GhostNGram.checkLocal c4871M c4871S 1) c4871tr.values = true := by
  decide +kernel
theorem c4871t_closed : every (GhostNGram.checkLocal c4871M c4871S 1) c4871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c4871tl c4871tr (by decide +kernel) c4871tl_closed c4871tr_closed
noncomputable def c4871 : VerifiedNonhalting4 := ⟨c4871M,
  GhostNGram.check_neverHalts c4871M c4871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4871t_closed)⟩
noncomputable def c4872M : Machine 4 := unpackMachine4 8862567497
noncomputable def c4872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30ffc3fc33fccfc0f03c43f200c0c3c33f0cce
noncomputable def c4872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4872t⟩
theorem c4872t_closed : every (GhostNGram.checkLocal c4872M c4872S 1) c4872t.values = true := by
  decide +kernel
noncomputable def c4872 : VerifiedNonhalting4 := ⟨c4872M,
  GhostNGram.check_neverHalts c4872M c4872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4872t_closed)⟩
noncomputable def c4873M : Machine 4 := unpackMachine4 8884967497
noncomputable def c4873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8cfe3ff00f10fc4f3c33f0c3c00c03f00cf03fc
noncomputable def c4873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fc0f333fccff3ccff33ffbc3333cfff3
noncomputable def c4873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c4873tl c4873tr
noncomputable def c4873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4873t⟩
theorem c4873tl_closed : every (GhostNGram.checkLocal c4873M c4873S 1) c4873tl.values = true := by
  decide +kernel
theorem c4873tr_closed : every (GhostNGram.checkLocal c4873M c4873S 1) c4873tr.values = true := by
  decide +kernel
theorem c4873t_closed : every (GhostNGram.checkLocal c4873M c4873S 1) c4873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c4873tl c4873tr (by decide +kernel) c4873tl_closed c4873tr_closed
noncomputable def c4873 : VerifiedNonhalting4 := ⟨c4873M,
  GhostNGram.check_neverHalts c4873M c4873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4873t_closed)⟩
noncomputable def c4874M : Machine 4 := unpackMachine4 8894567497
noncomputable def c4874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3ff00f10fc8f3c00c033030f0cfc
noncomputable def c4874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcffc3fccf0f3fff3f0cff33f3cfc0f
noncomputable def c4874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c4874tl c4874tr
noncomputable def c4874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4874t⟩
theorem c4874tl_closed : every (GhostNGram.checkLocal c4874M c4874S 1) c4874tl.values = true := by
  decide +kernel
theorem c4874tr_closed : every (GhostNGram.checkLocal c4874M c4874S 1) c4874tr.values = true := by
  decide +kernel
theorem c4874t_closed : every (GhostNGram.checkLocal c4874M c4874S 1) c4874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c4874tl c4874tr (by decide +kernel) c4874tl_closed c4874tr_closed
noncomputable def c4874 : VerifiedNonhalting4 := ⟨c4874M,
  GhostNGram.check_neverHalts c4874M c4874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4874t_closed)⟩
noncomputable def c4875M : Machine 4 := unpackMachine4 8897767497
noncomputable def c4875tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33fcccffc03c43f20cf0f3c00c033030f0cfc
noncomputable def c4875tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcff03ff0ff3ccff3ffccccf
noncomputable def c4875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c4875tl c4875tr
noncomputable def c4875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4875t⟩
theorem c4875tl_closed : every (GhostNGram.checkLocal c4875M c4875S 1) c4875tl.values = true := by
  decide +kernel
theorem c4875tr_closed : every (GhostNGram.checkLocal c4875M c4875S 1) c4875tr.values = true := by
  decide +kernel
theorem c4875t_closed : every (GhostNGram.checkLocal c4875M c4875S 1) c4875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c4875tl c4875tr (by decide +kernel) c4875tl_closed c4875tr_closed
noncomputable def c4875 : VerifiedNonhalting4 := ⟨c4875M,
  GhostNGram.check_neverHalts c4875M c4875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4875t_closed)⟩
noncomputable def c4876M : Machine 4 := unpackMachine4 8964975497
noncomputable def c4876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f30343f20f380f133c40fc00c303033f000d
noncomputable def c4876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4876t⟩
theorem c4876t_closed : every (GhostNGram.checkLocal c4876M c4876S 1) c4876t.values = true := by
  decide +kernel
noncomputable def c4876 : VerifiedNonhalting4 := ⟨c4876M,
  GhostNGram.check_neverHalts c4876M c4876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4876t_closed)⟩
noncomputable def c4877M : Machine 4 := unpackMachine4 8980975497
noncomputable def c4877tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cfc0cfc3ff333000c30300cc30f0
noncomputable def c4877tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33c3f23fc4c0d3c343ce
noncomputable def c4877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c4877tl c4877tr
noncomputable def c4877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4877t⟩
theorem c4877tl_closed : every (GhostNGram.checkLocal c4877M c4877S 1) c4877tl.values = true := by
  decide +kernel
theorem c4877tr_closed : every (GhostNGram.checkLocal c4877M c4877S 1) c4877tr.values = true := by
  decide +kernel
theorem c4877t_closed : every (GhostNGram.checkLocal c4877M c4877S 1) c4877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c4877tl c4877tr (by decide +kernel) c4877tl_closed c4877tr_closed
noncomputable def c4877 : VerifiedNonhalting4 := ⟨c4877M,
  GhostNGram.check_neverHalts c4877M c4877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4877t_closed)⟩
noncomputable def c4878M : Machine 4 := unpackMachine4 8987375497
noncomputable def c4878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f103c4cf10ff00fc33f0ffccfc0cf00fc00f000c3030c3c0ff0
noncomputable def c4878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cc0ff03fccf0fc83cd0cc830d0034c0d3c343ce
noncomputable def c4878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4878tl c4878tr
noncomputable def c4878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4878t⟩
theorem c4878tl_closed : every (GhostNGram.checkLocal c4878M c4878S 1) c4878tl.values = true := by
  decide +kernel
theorem c4878tr_closed : every (GhostNGram.checkLocal c4878M c4878S 1) c4878tr.values = true := by
  decide +kernel
theorem c4878t_closed : every (GhostNGram.checkLocal c4878M c4878S 1) c4878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4878tl c4878tr (by decide +kernel) c4878tl_closed c4878tr_closed
noncomputable def c4878 : VerifiedNonhalting4 := ⟨c4878M,
  GhostNGram.check_neverHalts c4878M c4878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4878t_closed)⟩
noncomputable def c4879M : Machine 4 := unpackMachine4 8996975497
noncomputable def c4879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30343f20ff80f100c303033f0cf1
noncomputable def c4879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4879t⟩
theorem c4879t_closed : every (GhostNGram.checkLocal c4879M c4879S 1) c4879t.values = true := by
  decide +kernel
noncomputable def c4879 : VerifiedNonhalting4 := ⟨c4879M,
  GhostNGram.check_neverHalts c4879M c4879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4879t_closed)⟩
noncomputable def c4880M : Machine 4 := unpackMachine4 9006575497
noncomputable def c4880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf10fc4cfc3ff00f1c3c03f000c303003c33f0
noncomputable def c4880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf0fc83fe303430d3c37c0f
noncomputable def c4880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c4880tl c4880tr
noncomputable def c4880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4880t⟩
theorem c4880tl_closed : every (GhostNGram.checkLocal c4880M c4880S 1) c4880tl.values = true := by
  decide +kernel
theorem c4880tr_closed : every (GhostNGram.checkLocal c4880M c4880S 1) c4880tr.values = true := by
  decide +kernel
theorem c4880t_closed : every (GhostNGram.checkLocal c4880M c4880S 1) c4880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c4880tl c4880tr (by decide +kernel) c4880tl_closed c4880tr_closed
noncomputable def c4880 : VerifiedNonhalting4 := ⟨c4880M,
  GhostNGram.check_neverHalts c4880M c4880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4880t_closed)⟩
noncomputable def c4881M : Machine 4 := unpackMachine4 9012975497
noncomputable def c4881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf133f0ffc03c43f000c3030c3c33f0
noncomputable def c4881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33c3f23fc4c0d3c343fe
noncomputable def c4881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4881tl c4881tr
noncomputable def c4881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4881t⟩
theorem c4881tl_closed : every (GhostNGram.checkLocal c4881M c4881S 1) c4881tl.values = true := by
  decide +kernel
theorem c4881tr_closed : every (GhostNGram.checkLocal c4881M c4881S 1) c4881tr.values = true := by
  decide +kernel
theorem c4881t_closed : every (GhostNGram.checkLocal c4881M c4881S 1) c4881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4881tl c4881tr (by decide +kernel) c4881tl_closed c4881tr_closed
noncomputable def c4881 : VerifiedNonhalting4 := ⟨c4881M,
  GhostNGram.check_neverHalts c4881M c4881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4881t_closed)⟩
noncomputable def c4882M : Machine 4 := unpackMachine4 9016175497
noncomputable def c4882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c4ffc03c73f000c3030c3c0cfc
noncomputable def c4882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33c3f23fc4c0d3c343fe
noncomputable def c4882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c4882tl c4882tr
noncomputable def c4882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4882t⟩
theorem c4882tl_closed : every (GhostNGram.checkLocal c4882M c4882S 1) c4882tl.values = true := by
  decide +kernel
theorem c4882tr_closed : every (GhostNGram.checkLocal c4882M c4882S 1) c4882tr.values = true := by
  decide +kernel
theorem c4882t_closed : every (GhostNGram.checkLocal c4882M c4882S 1) c4882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c4882tl c4882tr (by decide +kernel) c4882tl_closed c4882tr_closed
noncomputable def c4882 : VerifiedNonhalting4 := ⟨c4882M,
  GhostNGram.check_neverHalts c4882M c4882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4882t_closed)⟩
noncomputable def c4883M : Machine 4 := unpackMachine4 9019375497
noncomputable def c4883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33c3f23034f0d0ff8cf13ff00f1cfc0030c0c30f033f0ff1
noncomputable def c4883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c4883t⟩
theorem c4883t_closed : every (GhostNGram.checkLocal c4883M c4883S 1) c4883t.values = true := by
  decide +kernel
noncomputable def c4883 : VerifiedNonhalting4 := ⟨c4883M,
  GhostNGram.check_neverHalts c4883M c4883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4883t_closed)⟩
noncomputable def c4884M : Machine 4 := unpackMachine4 9153783497
noncomputable def c4884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df0370f1c0c40f10034cfcf3f0c3c00c0c30f0f0031
noncomputable def c4884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00fc0fcfc8ff2ffc8cf2f3c80f2c337032c3c83f2
noncomputable def c4884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4884tl c4884tr
noncomputable def c4884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4884t⟩
theorem c4884tl_closed : every (GhostNGram.checkLocal c4884M c4884S 1) c4884tl.values = true := by
  decide +kernel
theorem c4884tr_closed : every (GhostNGram.checkLocal c4884M c4884S 1) c4884tr.values = true := by
  decide +kernel
theorem c4884t_closed : every (GhostNGram.checkLocal c4884M c4884S 1) c4884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4884tl c4884tr (by decide +kernel) c4884tl_closed c4884tr_closed
noncomputable def c4884 : VerifiedNonhalting4 := ⟨c4884M,
  GhostNGram.check_neverHalts c4884M c4884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4884t_closed)⟩
noncomputable def c4885M : Machine 4 := unpackMachine4 9217783497
noncomputable def c4885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c70f13037cfc00c3c3c33f3031
noncomputable def c4885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000f003f00cff2f3c83f2cfcbff2
noncomputable def c4885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c4885tl c4885tr
noncomputable def c4885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4885t⟩
theorem c4885tl_closed : every (GhostNGram.checkLocal c4885M c4885S 1) c4885tl.values = true := by
  decide +kernel
theorem c4885tr_closed : every (GhostNGram.checkLocal c4885M c4885S 1) c4885tr.values = true := by
  decide +kernel
theorem c4885t_closed : every (GhostNGram.checkLocal c4885M c4885S 1) c4885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c4885tl c4885tr (by decide +kernel) c4885tl_closed c4885tr_closed
noncomputable def c4885 : VerifiedNonhalting4 := ⟨c4885M,
  GhostNGram.check_neverHalts c4885M c4885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4885t_closed)⟩
noncomputable def c4886M : Machine 4 := unpackMachine4 9537783497
noncomputable def c4886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3703103c4cfc00c0c3cf0f0031
noncomputable def c4886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303fcf2f0340f233c83f2
noncomputable def c4886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c4886tl c4886tr
noncomputable def c4886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4886t⟩
theorem c4886tl_closed : every (GhostNGram.checkLocal c4886M c4886S 1) c4886tl.values = true := by
  decide +kernel
theorem c4886tr_closed : every (GhostNGram.checkLocal c4886M c4886S 1) c4886tr.values = true := by
  decide +kernel
theorem c4886t_closed : every (GhostNGram.checkLocal c4886M c4886S 1) c4886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c4886tl c4886tr (by decide +kernel) c4886tl_closed c4886tr_closed
noncomputable def c4886 : VerifiedNonhalting4 := ⟨c4886M,
  GhostNGram.check_neverHalts c4886M c4886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4886t_closed)⟩
noncomputable def c4887M : Machine 4 := unpackMachine4 9793783497
noncomputable def c4887tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df0370f1c0c40f1c034cfcf3f0c3c00c3c30f0f0031
noncomputable def c4887tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0fcfc8ff2ffc8cf2f3c80f2f337c32c3c83f2
noncomputable def c4887t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4887tl c4887tr
noncomputable def c4887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4887t⟩
theorem c4887tl_closed : every (GhostNGram.checkLocal c4887M c4887S 1) c4887tl.values = true := by
  decide +kernel
theorem c4887tr_closed : every (GhostNGram.checkLocal c4887M c4887S 1) c4887tr.values = true := by
  decide +kernel
theorem c4887t_closed : every (GhostNGram.checkLocal c4887M c4887S 1) c4887t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4887tl c4887tr (by decide +kernel) c4887tl_closed c4887tr_closed
noncomputable def c4887 : VerifiedNonhalting4 := ⟨c4887M,
  GhostNGram.check_neverHalts c4887M c4887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4887t_closed)⟩
noncomputable def c4888M : Machine 4 := unpackMachine4 10177783497
noncomputable def c4888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc370f13037c0df3f303100c3c3c33f00f1
noncomputable def c4888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33f03cccf0fc8ff2fc34cf2f3cbff2
noncomputable def c4888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c4888tl c4888tr
noncomputable def c4888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4888t⟩
theorem c4888tl_closed : every (GhostNGram.checkLocal c4888M c4888S 1) c4888tl.values = true := by
  decide +kernel
theorem c4888tr_closed : every (GhostNGram.checkLocal c4888M c4888S 1) c4888tr.values = true := by
  decide +kernel
theorem c4888t_closed : every (GhostNGram.checkLocal c4888M c4888S 1) c4888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c4888tl c4888tr (by decide +kernel) c4888tl_closed c4888tr_closed
noncomputable def c4888 : VerifiedNonhalting4 := ⟨c4888M,
  GhostNGram.check_neverHalts c4888M c4888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4888t_closed)⟩
noncomputable def c4889M : Machine 4 := unpackMachine4 8964991497
noncomputable def c4889tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0370f13037cfc00c0c3033f00f1
noncomputable def c4889tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fff2003b3f2c3370320fc8ff2
noncomputable def c4889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4889tl c4889tr
noncomputable def c4889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4889t⟩
theorem c4889tl_closed : every (GhostNGram.checkLocal c4889M c4889S 1) c4889tl.values = true := by
  decide +kernel
theorem c4889tr_closed : every (GhostNGram.checkLocal c4889M c4889S 1) c4889tr.values = true := by
  decide +kernel
theorem c4889t_closed : every (GhostNGram.checkLocal c4889M c4889S 1) c4889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4889tl c4889tr (by decide +kernel) c4889tl_closed c4889tr_closed
noncomputable def c4889 : VerifiedNonhalting4 := ⟨c4889M,
  GhostNGram.check_neverHalts c4889M c4889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4889t_closed)⟩
noncomputable def c4890M : Machine 4 := unpackMachine4 8971391497
noncomputable def c4890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4c0df037cfc00c0c3033f00f1
noncomputable def c4890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fff2003b3f200cb0320fc8ff2
noncomputable def c4890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4890tl c4890tr
noncomputable def c4890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4890t⟩
theorem c4890tl_closed : every (GhostNGram.checkLocal c4890M c4890S 1) c4890tl.values = true := by
  decide +kernel
theorem c4890tr_closed : every (GhostNGram.checkLocal c4890M c4890S 1) c4890tr.values = true := by
  decide +kernel
theorem c4890t_closed : every (GhostNGram.checkLocal c4890M c4890S 1) c4890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4890tl c4890tr (by decide +kernel) c4890tl_closed c4890tr_closed
noncomputable def c4890 : VerifiedNonhalting4 := ⟨c4890M,
  GhostNGram.check_neverHalts c4890M c4890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4890t_closed)⟩
noncomputable def c4891M : Machine 4 := unpackMachine4 8980991497
noncomputable def c4891tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33c43cf10f3f000f10c3c4cf30ccfc33030000c0c03003cc030fc
noncomputable def c4891tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00f3fc3f000e00f3b03ce300c8cf320f034c0cd33f3403f2
noncomputable def c4891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c4891tl c4891tr
noncomputable def c4891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c4891t⟩
theorem c4891tl_closed : every (GhostNGram.checkLocal c4891M c4891S 2) c4891tl.values = true := by
  decide +kernel
theorem c4891tr_closed : every (GhostNGram.checkLocal c4891M c4891S 2) c4891tr.values = true := by
  decide +kernel
theorem c4891t_closed : every (GhostNGram.checkLocal c4891M c4891S 2) c4891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c4891tl c4891tr (by decide +kernel) c4891tl_closed c4891tr_closed
noncomputable def c4891 : VerifiedNonhalting4 := ⟨c4891M,
  GhostNGram.check_neverHalts c4891M c4891S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4891t_closed)⟩
noncomputable def c4892M : Machine 4 := unpackMachine4 8987391497
noncomputable def c4892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4c0df037cfc00c0c3033f00f1
noncomputable def c4892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fff2003b3f200cb0320fc8ff2
noncomputable def c4892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4892tl c4892tr
noncomputable def c4892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4892t⟩
theorem c4892tl_closed : every (GhostNGram.checkLocal c4892M c4892S 1) c4892tl.values = true := by
  decide +kernel
theorem c4892tr_closed : every (GhostNGram.checkLocal c4892M c4892S 1) c4892tr.values = true := by
  decide +kernel
theorem c4892t_closed : every (GhostNGram.checkLocal c4892M c4892S 1) c4892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4892tl c4892tr (by decide +kernel) c4892tl_closed c4892tr_closed
noncomputable def c4892 : VerifiedNonhalting4 := ⟨c4892M,
  GhostNGram.check_neverHalts c4892M c4892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4892t_closed)⟩
noncomputable def c4893M : Machine 4 := unpackMachine4 8996991497
noncomputable def c4893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0370f13037cfc00c0c3033f00f1
noncomputable def c4893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fff200fb3f2c3370320fc8ff2
noncomputable def c4893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4893tl c4893tr
noncomputable def c4893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4893t⟩
theorem c4893tl_closed : every (GhostNGram.checkLocal c4893M c4893S 1) c4893tl.values = true := by
  decide +kernel
theorem c4893tr_closed : every (GhostNGram.checkLocal c4893M c4893S 1) c4893tr.values = true := by
  decide +kernel
theorem c4893t_closed : every (GhostNGram.checkLocal c4893M c4893S 1) c4893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4893tl c4893tr (by decide +kernel) c4893tl_closed c4893tr_closed
noncomputable def c4893 : VerifiedNonhalting4 := ⟨c4893M,
  GhostNGram.check_neverHalts c4893M c4893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4893t_closed)⟩
noncomputable def c4894M : Machine 4 := unpackMachine4 9000191497
noncomputable def c4894tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3370f13037c0df3f0c3100c0c3033f00f1
noncomputable def c4894tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f00f80fec3f8ff2c0c83f2cfcbff2
noncomputable def c4894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c4894tl c4894tr
noncomputable def c4894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4894t⟩
theorem c4894tl_closed : every (GhostNGram.checkLocal c4894M c4894S 1) c4894tl.values = true := by
  decide +kernel
theorem c4894tr_closed : every (GhostNGram.checkLocal c4894M c4894S 1) c4894tr.values = true := by
  decide +kernel
theorem c4894t_closed : every (GhostNGram.checkLocal c4894M c4894S 1) c4894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c4894tl c4894tr (by decide +kernel) c4894tl_closed c4894tr_closed
noncomputable def c4894 : VerifiedNonhalting4 := ⟨c4894M,
  GhostNGram.check_neverHalts c4894M c4894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4894t_closed)⟩
noncomputable def c4895M : Machine 4 := unpackMachine4 9003391497
noncomputable def c4895tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcdc3370f13037c0d33f3cfc00c0c30f0c00f1
noncomputable def c4895tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fff200fb03e0fcb3f2f33703230c8ff2
noncomputable def c4895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4895tl c4895tr
noncomputable def c4895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4895t⟩
theorem c4895tl_closed : every (GhostNGram.checkLocal c4895M c4895S 1) c4895tl.values = true := by
  decide +kernel
theorem c4895tr_closed : every (GhostNGram.checkLocal c4895M c4895S 1) c4895tr.values = true := by
  decide +kernel
theorem c4895t_closed : every (GhostNGram.checkLocal c4895M c4895S 1) c4895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4895tl c4895tr (by decide +kernel) c4895tl_closed c4895tr_closed
noncomputable def c4895 : VerifiedNonhalting4 := ⟨c4895M,
  GhostNGram.check_neverHalts c4895M c4895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4895t_closed)⟩
noncomputable def c4896M : Machine 4 := unpackMachine4 9012991497
noncomputable def c4896tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 14 0xae6009d722b9a57f5c8513665c6e075257f57099bd59de5266d9971b8513d635cf001c00cd140073c3345266c0003000000000c0144c0003000008cf0c00750027570
noncomputable def c4896tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x2b9a5c726dbab275666544f582e5d0072758d4401dfd6351ae6003c9b401cf294351d40037134000f0c501bab95fb75000000c50100700a50d47525c5c4d
noncomputable def c4896tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 200454335956) c4896tll c4896tlr
noncomputable def c4896trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x1bb89d6b824ee7f5ae0ab98001b421d40004ca875233d32a4ee275ae0947000090e9b2000243a66f582eddbab0109ad6eae5a26b50000c51c0800358cf1e
noncomputable def c4896trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 4 13 0x135c9d608f4d77f5823dbddfd6067aed000409dbdc9d6067aed665a1fe6c9995fc61cd000283dbbb5665aeae66656e893bb5665ae51c6657f1873633ca0f
noncomputable def c4896tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 119084510082) c4896trl c4896trr
noncomputable def c4896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 200487557529) c4896tl c4896tr
noncomputable def c4896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 2 6 0x7f5275665d6395fd598cf0093c3003000), (unpackWindows 9 2 6 0x6ee4eebabae699b1d4513007000), c4896t⟩
theorem c4896tll_closed : every (GhostNGram.checkLocal c4896M c4896S 1) c4896tll.values = true := by
  decide +kernel
theorem c4896tlr_closed : every (GhostNGram.checkLocal c4896M c4896S 1) c4896tlr.values = true := by
  decide +kernel
theorem c4896tl_closed : every (GhostNGram.checkLocal c4896M c4896S 1) c4896tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 200454335956) c4896tll c4896tlr (by decide +kernel) c4896tll_closed c4896tlr_closed
theorem c4896trl_closed : every (GhostNGram.checkLocal c4896M c4896S 1) c4896trl.values = true := by
  decide +kernel
theorem c4896trr_closed : every (GhostNGram.checkLocal c4896M c4896S 1) c4896trr.values = true := by
  decide +kernel
theorem c4896tr_closed : every (GhostNGram.checkLocal c4896M c4896S 1) c4896tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 119084510082) c4896trl c4896trr (by decide +kernel) c4896trl_closed c4896trr_closed
theorem c4896t_closed : every (GhostNGram.checkLocal c4896M c4896S 1) c4896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 200487557529) c4896tl c4896tr (by decide +kernel) c4896tl_closed c4896tr_closed
noncomputable def c4896 : VerifiedNonhalting4 := ⟨c4896M,
  GhostNGram.check_neverHalts c4896M c4896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4896t_closed)⟩
noncomputable def c4897M : Machine 4 := unpackMachine4 9016191497
noncomputable def c4897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0370f13037cfc00c0c3033f00f1
noncomputable def c4897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fff200fb3f2c3370320fc8ff2
noncomputable def c4897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4897tl c4897tr
noncomputable def c4897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4897t⟩
theorem c4897tl_closed : every (GhostNGram.checkLocal c4897M c4897S 1) c4897tl.values = true := by
  decide +kernel
theorem c4897tr_closed : every (GhostNGram.checkLocal c4897M c4897S 1) c4897tr.values = true := by
  decide +kernel
theorem c4897t_closed : every (GhostNGram.checkLocal c4897M c4897S 1) c4897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4897tl c4897tr (by decide +kernel) c4897tl_closed c4897tr_closed
noncomputable def c4897 : VerifiedNonhalting4 := ⟨c4897M,
  GhostNGram.check_neverHalts c4897M c4897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4897t_closed)⟩
noncomputable def c4898M : Machine 4 := unpackMachine4 9025799497
noncomputable def c4898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003f03cff20fcb3f2ffcb0f13037cfc00c0cfc03c7c0d
noncomputable def c4898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4898t⟩
theorem c4898t_closed : every (GhostNGram.checkLocal c4898M c4898S 1) c4898t.values = true := by
  decide +kernel
noncomputable def c4898 : VerifiedNonhalting4 := ⟨c4898M,
  GhostNGram.check_neverHalts c4898M c4898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4898t_closed)⟩
noncomputable def c4899M : Machine 4 := unpackMachine4 9089799497
noncomputable def c4899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df03703103c70f133f3cfc00c0c3cf0f0031
noncomputable def c4899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fff2c00fc030fcb3f2c3c8cf2f3c8ff2
noncomputable def c4899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4899tl c4899tr
noncomputable def c4899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4899t⟩
theorem c4899tl_closed : every (GhostNGram.checkLocal c4899M c4899S 1) c4899tl.values = true := by
  decide +kernel
theorem c4899tr_closed : every (GhostNGram.checkLocal c4899M c4899S 1) c4899tr.values = true := by
  decide +kernel
theorem c4899t_closed : every (GhostNGram.checkLocal c4899M c4899S 1) c4899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4899tl c4899tr (by decide +kernel) c4899tl_closed c4899tr_closed
noncomputable def c4899 : VerifiedNonhalting4 := ⟨c4899M,
  GhostNGram.check_neverHalts c4899M c4899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4899t_closed)⟩
noncomputable def c4900M : Machine 4 := unpackMachine4 9153799497
noncomputable def c4900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cd30340f1c3c7c0d00c4cfcf3f0c3c00c0c30f0f3031
noncomputable def c4900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff03f0033fcbff2f00fcf20fcb0f2c0c80f233cb3f2
noncomputable def c4900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c4900tl c4900tr
noncomputable def c4900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4900t⟩
theorem c4900tl_closed : every (GhostNGram.checkLocal c4900M c4900S 1) c4900tl.values = true := by
  decide +kernel
theorem c4900tr_closed : every (GhostNGram.checkLocal c4900M c4900S 1) c4900tr.values = true := by
  decide +kernel
theorem c4900t_closed : every (GhostNGram.checkLocal c4900M c4900S 1) c4900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c4900tl c4900tr (by decide +kernel) c4900tl_closed c4900tr_closed
noncomputable def c4900 : VerifiedNonhalting4 := ⟨c4900M,
  GhostNGram.check_neverHalts c4900M c4900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4900t_closed)⟩
noncomputable def c4901M : Machine 4 := unpackMachine4 9217799497
noncomputable def c4901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00fc0fffcb3f23fc8003f0370f13037cfc00c0cfc03c43f2
noncomputable def c4901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4901t⟩
theorem c4901t_closed : every (GhostNGram.checkLocal c4901M c4901S 1) c4901t.values = true := by
  decide +kernel
noncomputable def c4901 : VerifiedNonhalting4 := ⟨c4901M,
  GhostNGram.check_neverHalts c4901M c4901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4901t_closed)⟩
noncomputable def c4902M : Machine 4 := unpackMachine4 9345799497
noncomputable def c4902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc0fc00c0f20fcbc03303403103c4c3c00c0c3033f00cd
noncomputable def c4902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4902t⟩
theorem c4902t_closed : every (GhostNGram.checkLocal c4902M c4902S 1) c4902t.values = true := by
  decide +kernel
noncomputable def c4902 : VerifiedNonhalting4 := ⟨c4902M,
  GhostNGram.check_neverHalts c4902M c4902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4902t_closed)⟩
noncomputable def c4903M : Machine 4 := unpackMachine4 9537799497
noncomputable def c4903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cc03000f003f00c0f20034c0d00c403030f0cfc03c43f2
noncomputable def c4903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4903t⟩
theorem c4903t_closed : every (GhostNGram.checkLocal c4903M c4903S 1) c4903t.values = true := by
  decide +kernel
noncomputable def c4903 : VerifiedNonhalting4 := ⟨c4903M,
  GhostNGram.check_neverHalts c4903M c4903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4903t_closed)⟩
noncomputable def c4904M : Machine 4 := unpackMachine4 9985799497
noncomputable def c4904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c83f23c340f130343cd3ff0f3c33f0ff000c0cf030f0331
noncomputable def c4904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfff3c0cff03ff0ff33fcf3cfcff33f0cf333c3cfff3
noncomputable def c4904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c4904tl c4904tr
noncomputable def c4904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4904t⟩
theorem c4904tl_closed : every (GhostNGram.checkLocal c4904M c4904S 1) c4904tl.values = true := by
  decide +kernel
theorem c4904tr_closed : every (GhostNGram.checkLocal c4904M c4904S 1) c4904tr.values = true := by
  decide +kernel
theorem c4904t_closed : every (GhostNGram.checkLocal c4904M c4904S 1) c4904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c4904tl c4904tr (by decide +kernel) c4904tl_closed c4904tr_closed
noncomputable def c4904 : VerifiedNonhalting4 := ⟨c4904M,
  GhostNGram.check_neverHalts c4904M c4904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4904t_closed)⟩
noncomputable def c4905M : Machine 4 := unpackMachine4 10177799497
noncomputable def c4905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333c0cfc3303c830d3c343f203c4ffc0cc4f3c00c0c3c33f0c0d
noncomputable def c4905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fc0ffc3fccf3fcc3f3cfcccf303cf0f3f3cfff3
noncomputable def c4905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c4905tl c4905tr
noncomputable def c4905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4905t⟩
theorem c4905tl_closed : every (GhostNGram.checkLocal c4905M c4905S 1) c4905tl.values = true := by
  decide +kernel
theorem c4905tr_closed : every (GhostNGram.checkLocal c4905M c4905S 1) c4905tr.values = true := by
  decide +kernel
theorem c4905t_closed : every (GhostNGram.checkLocal c4905M c4905S 1) c4905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c4905tl c4905tr (by decide +kernel) c4905tl_closed c4905tr_closed
noncomputable def c4905 : VerifiedNonhalting4 := ⟨c4905M,
  GhostNGram.check_neverHalts c4905M c4905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4905t_closed)⟩
noncomputable def c4906M : Machine 4 := unpackMachine4 9089815497
noncomputable def c4906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f300fc03f3cbc0d33c83f203c4cfcc0c4c3c00c003cf0f0c0d
noncomputable def c4906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4906t⟩
theorem c4906t_closed : every (GhostNGram.checkLocal c4906M c4906S 1) c4906t.values = true := by
  decide +kernel
noncomputable def c4906 : VerifiedNonhalting4 := ⟨c4906M,
  GhostNGram.check_neverHalts c4906M c4906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4906t_closed)⟩
noncomputable def c4907M : Machine 4 := unpackMachine4 9153815497
noncomputable def c4907tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcc333300fcc00330000c33030cf0c03330
noncomputable def c4907tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c43cfc003c4003ccf3c333f0cffc030fc
noncomputable def c4907tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209136) c4907tll c4907tlr
noncomputable def c4907trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330c8cfcd300c8cccd0f034c0cd03334c3cd
noncomputable def c4907trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc3cfc0f3cc3c3c0333cc803f20c00cf00f
noncomputable def c4907tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c4907trl c4907trr
noncomputable def c4907t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12301) c4907tl c4907tr
noncomputable def c4907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c4907t⟩
theorem c4907tll_closed : every (GhostNGram.checkLocal c4907M c4907S 2) c4907tll.values = true := by
  decide +kernel
theorem c4907tlr_closed : every (GhostNGram.checkLocal c4907M c4907S 2) c4907tlr.values = true := by
  decide +kernel
theorem c4907tl_closed : every (GhostNGram.checkLocal c4907M c4907S 2) c4907tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209136) c4907tll c4907tlr (by decide +kernel) c4907tll_closed c4907tlr_closed
theorem c4907trl_closed : every (GhostNGram.checkLocal c4907M c4907S 2) c4907trl.values = true := by
  decide +kernel
theorem c4907trr_closed : every (GhostNGram.checkLocal c4907M c4907S 2) c4907trr.values = true := by
  decide +kernel
theorem c4907tr_closed : every (GhostNGram.checkLocal c4907M c4907S 2) c4907tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c4907trl c4907trr (by decide +kernel) c4907trl_closed c4907trr_closed
theorem c4907t_closed : every (GhostNGram.checkLocal c4907M c4907S 2) c4907t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12301) c4907tl c4907tr (by decide +kernel) c4907tl_closed c4907tr_closed
noncomputable def c4907 : VerifiedNonhalting4 := ⟨c4907M,
  GhostNGram.check_neverHalts c4907M c4907S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4907t_closed)⟩
noncomputable def c4908M : Machine 4 := unpackMachine4 9217815497
noncomputable def c4908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037cfc03c70f130f3c3c00c003cc0f0cfc
noncomputable def c4908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc00cc03f00fff20fcb3f23fc8003
noncomputable def c4908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c4908tl c4908tr
noncomputable def c4908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4908t⟩
theorem c4908tl_closed : every (GhostNGram.checkLocal c4908M c4908S 1) c4908tl.values = true := by
  decide +kernel
theorem c4908tr_closed : every (GhostNGram.checkLocal c4908M c4908S 1) c4908tr.values = true := by
  decide +kernel
theorem c4908t_closed : every (GhostNGram.checkLocal c4908M c4908S 1) c4908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c4908tl c4908tr (by decide +kernel) c4908tl_closed c4908tr_closed
noncomputable def c4908 : VerifiedNonhalting4 := ⟨c4908M,
  GhostNGram.check_neverHalts c4908M c4908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4908t_closed)⟩
noncomputable def c4909M : Machine 4 := unpackMachine4 9345815497
noncomputable def c4909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c3f2300c0f100c003c33f0c0d
noncomputable def c4909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4909t⟩
theorem c4909t_closed : every (GhostNGram.checkLocal c4909M c4909S 1) c4909t.values = true := by
  decide +kernel
noncomputable def c4909 : VerifiedNonhalting4 := ⟨c4909M,
  GhostNGram.check_neverHalts c4909M c4909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4909t_closed)⟩
noncomputable def c4910M : Machine 4 := unpackMachine4 9409815497
noncomputable def c4910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30343f2300c0f100c003c33f000d
noncomputable def c4910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4910t⟩
theorem c4910t_closed : every (GhostNGram.checkLocal c4910M c4910S 1) c4910t.values = true := by
  decide +kernel
noncomputable def c4910 : VerifiedNonhalting4 := ⟨c4910M,
  GhostNGram.check_neverHalts c4910M c4910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4910t_closed)⟩
noncomputable def c4911M : Machine 4 := unpackMachine4 9537815497
noncomputable def c4911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f300c0f20fcbc03003403103c4c3c00c003c33f0c0d
noncomputable def c4911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4911t⟩
theorem c4911t_closed : every (GhostNGram.checkLocal c4911M c4911S 1) c4911t.values = true := by
  decide +kernel
noncomputable def c4911 : VerifiedNonhalting4 := ⟨c4911M,
  GhostNGram.check_neverHalts c4911M c4911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4911t_closed)⟩
noncomputable def c4912M : Machine 4 := unpackMachine4 9665815497
noncomputable def c4912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3cfcf0cfc30f3c3c00c3c3000f033c
noncomputable def c4912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff0cccf3f3cc3f2f034ccdf334c33
noncomputable def c4912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c4912tl c4912tr
noncomputable def c4912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4912t⟩
theorem c4912tl_closed : every (GhostNGram.checkLocal c4912M c4912S 1) c4912tl.values = true := by
  decide +kernel
theorem c4912tr_closed : every (GhostNGram.checkLocal c4912M c4912S 1) c4912tr.values = true := by
  decide +kernel
theorem c4912t_closed : every (GhostNGram.checkLocal c4912M c4912S 1) c4912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c4912tl c4912tr (by decide +kernel) c4912tl_closed c4912tr_closed
noncomputable def c4912 : VerifiedNonhalting4 := ⟨c4912M,
  GhostNGram.check_neverHalts c4912M c4912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4912t_closed)⟩
noncomputable def c4913M : Machine 4 := unpackMachine4 9857815497
noncomputable def c4913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0ff0343f230cccfc03c4c3c00c003cf0f0c0d
noncomputable def c4913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4913t⟩
theorem c4913t_closed : every (GhostNGram.checkLocal c4913M c4913S 1) c4913t.values = true := by
  decide +kernel
noncomputable def c4913 : VerifiedNonhalting4 := ⟨c4913M,
  GhostNGram.check_neverHalts c4913M c4913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4913t_closed)⟩
noncomputable def c4914M : Machine 4 := unpackMachine4 9985815497
noncomputable def c4914t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc0d0fc8c3333f00f100c003c03f000d
noncomputable def c4914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4914t⟩
theorem c4914t_closed : every (GhostNGram.checkLocal c4914M c4914S 1) c4914t.values = true := by
  decide +kernel
noncomputable def c4914 : VerifiedNonhalting4 := ⟨c4914M,
  GhostNGram.check_neverHalts c4914M c4914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4914t_closed)⟩
noncomputable def c4915M : Machine 4 := unpackMachine4 10049815497
noncomputable def c4915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0f0fc8c333ccc0f1303403c00c033033f00cd
noncomputable def c4915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c4915t⟩
theorem c4915t_closed : every (GhostNGram.checkLocal c4915M c4915S 1) c4915t.values = true := by
  decide +kernel
noncomputable def c4915 : VerifiedNonhalting4 := ⟨c4915M,
  GhostNGram.check_neverHalts c4915M c4915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4915t_closed)⟩
noncomputable def c4916M : Machine 4 := unpackMachine4 10177815497
noncomputable def c4916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf20fc830d03c4c0d3c34cfc3ff0c3c00c003c3cf0331
noncomputable def c4916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf033cccff33fff3f03ff33f0ccf33f3cff0f
noncomputable def c4916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c4916tl c4916tr
noncomputable def c4916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4916t⟩
theorem c4916tl_closed : every (GhostNGram.checkLocal c4916M c4916S 1) c4916tl.values = true := by
  decide +kernel
theorem c4916tr_closed : every (GhostNGram.checkLocal c4916M c4916S 1) c4916tr.values = true := by
  decide +kernel
theorem c4916t_closed : every (GhostNGram.checkLocal c4916M c4916S 1) c4916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c4916tl c4916tr (by decide +kernel) c4916tl_closed c4916tr_closed
noncomputable def c4916 : VerifiedNonhalting4 := ⟨c4916M,
  GhostNGram.check_neverHalts c4916M c4916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4916t_closed)⟩
noncomputable def c4917M : Machine 4 := unpackMachine4 9089823497
noncomputable def c4917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c3f2f00ccf2f0340f2f3c800dc0c40f133f003030f3c3c00c4c0d
noncomputable def c4917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4917t⟩
theorem c4917t_closed : every (GhostNGram.checkLocal c4917M c4917S 1) c4917t.values = true := by
  decide +kernel
noncomputable def c4917 : VerifiedNonhalting4 := ⟨c4917M,
  GhostNGram.check_neverHalts c4917M c4917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4917t_closed)⟩
noncomputable def c4918M : Machine 4 := unpackMachine4 9217823497
noncomputable def c4918tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x194e08000014c91d000e00298f40000003281000000006000038003794000ea649e500002992281
noncomputable def c4918tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1de053212df080000a2b3be0002a0ce10a00004034210000100e88400004038510000100c077800050f
noncomputable def c4918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52712322) c4918tl c4918tr
noncomputable def c4918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2992029800280018000), (unpackWindows 9 3 5 0x42147c2077c0077c288a21084200038000), c4918t⟩
theorem c4918tl_closed : every (GhostNGram.checkLocal c4918M c4918S 2) c4918tl.values = true := by
  decide +kernel
theorem c4918tr_closed : every (GhostNGram.checkLocal c4918M c4918S 2) c4918tr.values = true := by
  decide +kernel
theorem c4918t_closed : every (GhostNGram.checkLocal c4918M c4918S 2) c4918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52712322) c4918tl c4918tr (by decide +kernel) c4918tl_closed c4918tr_closed
noncomputable def c4918 : VerifiedNonhalting4 := ⟨c4918M,
  GhostNGram.check_neverHalts c4918M c4918S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4918t_closed)⟩
noncomputable def c4919M : Machine 4 := unpackMachine4 9345823497
noncomputable def c4919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03cc0d03c83f200c40f100c0c3c33f000d
noncomputable def c4919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4919t⟩
theorem c4919t_closed : every (GhostNGram.checkLocal c4919M c4919S 1) c4919t.values = true := by
  decide +kernel
noncomputable def c4919 : VerifiedNonhalting4 := ⟨c4919M,
  GhostNGram.check_neverHalts c4919M c4919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4919t_closed)⟩
noncomputable def c4920M : Machine 4 := unpackMachine4 9409823497
noncomputable def c4920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03f03cc0d03c83f200c40f100c0c3c33f000d
noncomputable def c4920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4920t⟩
theorem c4920t_closed : every (GhostNGram.checkLocal c4920M c4920S 1) c4920t.values = true := by
  decide +kernel
noncomputable def c4920 : VerifiedNonhalting4 := ⟨c4920M,
  GhostNGram.check_neverHalts c4920M c4920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4920t_closed)⟩
noncomputable def c4921M : Machine 4 := unpackMachine4 9537823497
noncomputable def c4921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f03c83f2f00c0f10034cfc00c0c3c00c4c0d
noncomputable def c4921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4921t⟩
theorem c4921t_closed : every (GhostNGram.checkLocal c4921M c4921S 1) c4921t.values = true := by
  decide +kernel
noncomputable def c4921 : VerifiedNonhalting4 := ⟨c4921M,
  GhostNGram.check_neverHalts c4921M c4921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4921t_closed)⟩
noncomputable def c4922M : Machine 4 := unpackMachine4 9665823497
noncomputable def c4922tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c4922tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30340f10037ffc33f3cfc3ff0031
noncomputable def c4922tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c4922tll c4922tlr
noncomputable def c4922trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8fcdff34ccd0c34f0dfc37ccd
noncomputable def c4922trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff3f0cff33f3cfc0f
noncomputable def c4922tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c4922trl c4922trr
noncomputable def c4922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c4922tl c4922tr
noncomputable def c4922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4922t⟩
theorem c4922tll_closed : every (GhostNGram.checkLocal c4922M c4922S 1) c4922tll.values = true := by
  decide +kernel
theorem c4922tlr_closed : every (GhostNGram.checkLocal c4922M c4922S 1) c4922tlr.values = true := by
  decide +kernel
theorem c4922tl_closed : every (GhostNGram.checkLocal c4922M c4922S 1) c4922tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c4922tll c4922tlr (by decide +kernel) c4922tll_closed c4922tlr_closed
theorem c4922trl_closed : every (GhostNGram.checkLocal c4922M c4922S 1) c4922trl.values = true := by
  decide +kernel
theorem c4922trr_closed : every (GhostNGram.checkLocal c4922M c4922S 1) c4922trr.values = true := by
  decide +kernel
theorem c4922tr_closed : every (GhostNGram.checkLocal c4922M c4922S 1) c4922tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c4922trl c4922trr (by decide +kernel) c4922trl_closed c4922trr_closed
theorem c4922t_closed : every (GhostNGram.checkLocal c4922M c4922S 1) c4922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c4922tl c4922tr (by decide +kernel) c4922tl_closed c4922tr_closed
noncomputable def c4922 : VerifiedNonhalting4 := ⟨c4922M,
  GhostNGram.check_neverHalts c4922M c4922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4922t_closed)⟩
noncomputable def c4923M : Machine 4 := unpackMachine4 9793823497
noncomputable def c4923tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe00214d4003be965350000042a874000215428100016550a0400052caa1d6ce20cd1f61b388000ca06ce347d1f60003a154694000000006000038003694000f6551a500000003281
noncomputable def c4923tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x76810a9d301db4b2a74ced9e6968aa3b6600222a8ed9be968aa01da000103c0768334b4d00000194e08ed98019a453b66fa3e914ed9e68fa4501db47d2d340002a85382
noncomputable def c4923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047094581) c4923tl c4923tr
noncomputable def c4923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0xce6967d2c0cd28fa595442a99a3df47d2ca021400200018000), (unpackWindows 4 3 5 0x3b6603b40038000), c4923t⟩
theorem c4923tl_closed : every (GhostNGram.checkLocal c4923M c4923S 2) c4923tl.values = true := by
  decide +kernel
theorem c4923tr_closed : every (GhostNGram.checkLocal c4923M c4923S 2) c4923tr.values = true := by
  decide +kernel
theorem c4923t_closed : every (GhostNGram.checkLocal c4923M c4923S 2) c4923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047094581) c4923tl c4923tr (by decide +kernel) c4923tl_closed c4923tr_closed
noncomputable def c4923 : VerifiedNonhalting4 := ⟨c4923M,
  GhostNGram.check_neverHalts c4923M c4923S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4923t_closed)⟩
noncomputable def c4924M : Machine 4 := unpackMachine4 9857823497
noncomputable def c4924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0ff0340f20fc80f10034cfc00c0c3c00c4c0d
noncomputable def c4924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4924t⟩
theorem c4924t_closed : every (GhostNGram.checkLocal c4924M c4924S 1) c4924t.values = true := by
  decide +kernel
noncomputable def c4924 : VerifiedNonhalting4 := ⟨c4924M,
  GhostNGram.check_neverHalts c4924M c4924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4924t_closed)⟩
noncomputable def c4925M : Machine 4 := unpackMachine4 9985823497
noncomputable def c4925t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03cc0d03c83f200c40f100c0c3c33f000d
noncomputable def c4925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4925t⟩
theorem c4925t_closed : every (GhostNGram.checkLocal c4925M c4925S 1) c4925t.values = true := by
  decide +kernel
noncomputable def c4925 : VerifiedNonhalting4 := ⟨c4925M,
  GhostNGram.check_neverHalts c4925M c4925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4925t_closed)⟩
noncomputable def c4926M : Machine 4 := unpackMachine4 10049823497
noncomputable def c4926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d3c340f10034c0d33f0ffc00c0c3c3cf0031
noncomputable def c4926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fff3f03ff0ff0cff333f340f20fcbcf3
noncomputable def c4926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c4926tl c4926tr
noncomputable def c4926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4926t⟩
theorem c4926tl_closed : every (GhostNGram.checkLocal c4926M c4926S 1) c4926tl.values = true := by
  decide +kernel
theorem c4926tr_closed : every (GhostNGram.checkLocal c4926M c4926S 1) c4926tr.values = true := by
  decide +kernel
theorem c4926t_closed : every (GhostNGram.checkLocal c4926M c4926S 1) c4926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c4926tl c4926tr (by decide +kernel) c4926tl_closed c4926tr_closed
noncomputable def c4926 : VerifiedNonhalting4 := ⟨c4926M,
  GhostNGram.check_neverHalts c4926M c4926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4926t_closed)⟩
noncomputable def c4927M : Machine 4 := unpackMachine4 10177823497
noncomputable def c4927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d3c340f10034c0d33f0ffc00c0c3c3cf0031
noncomputable def c4927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0f333fccff3cfff30fcbc33fccfc0f
noncomputable def c4927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4927tl c4927tr
noncomputable def c4927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4927t⟩
theorem c4927tl_closed : every (GhostNGram.checkLocal c4927M c4927S 1) c4927tl.values = true := by
  decide +kernel
theorem c4927tr_closed : every (GhostNGram.checkLocal c4927M c4927S 1) c4927tr.values = true := by
  decide +kernel
theorem c4927t_closed : every (GhostNGram.checkLocal c4927M c4927S 1) c4927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4927tl c4927tr (by decide +kernel) c4927tl_closed c4927tr_closed
noncomputable def c4927 : VerifiedNonhalting4 := ⟨c4927M,
  GhostNGram.check_neverHalts c4927M c4927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4927t_closed)⟩
noncomputable def c4928M : Machine 4 := unpackMachine4 8965031497
noncomputable def c4928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc800e03c403033f0c0d
noncomputable def c4928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4928t⟩
theorem c4928t_closed : every (GhostNGram.checkLocal c4928M c4928S 1) c4928t.values = true := by
  decide +kernel
noncomputable def c4928 : VerifiedNonhalting4 := ⟨c4928M,
  GhostNGram.check_neverHalts c4928M c4928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4928t_closed)⟩
noncomputable def c4929M : Machine 4 := unpackMachine4 8971431497
noncomputable def c4929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34ffc03c4c0d33c0ff000c0c303cc0cfc
noncomputable def c4929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33c3f20f340320cc800e
noncomputable def c4929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4929tl c4929tr
noncomputable def c4929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4929t⟩
theorem c4929tl_closed : every (GhostNGram.checkLocal c4929M c4929S 1) c4929tl.values = true := by
  decide +kernel
theorem c4929tr_closed : every (GhostNGram.checkLocal c4929M c4929S 1) c4929tr.values = true := by
  decide +kernel
theorem c4929t_closed : every (GhostNGram.checkLocal c4929M c4929S 1) c4929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4929tl c4929tr (by decide +kernel) c4929tl_closed c4929tr_closed
noncomputable def c4929 : VerifiedNonhalting4 := ⟨c4929M,
  GhostNGram.check_neverHalts c4929M c4929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4929t_closed)⟩
noncomputable def c4930M : Machine 4 := unpackMachine4 8981031497
noncomputable def c4930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc800e03c403033f0c0d
noncomputable def c4930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4930t⟩
theorem c4930t_closed : every (GhostNGram.checkLocal c4930M c4930S 1) c4930t.values = true := by
  decide +kernel
noncomputable def c4930 : VerifiedNonhalting4 := ⟨c4930M,
  GhostNGram.check_neverHalts c4930M c4930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4930t_closed)⟩
noncomputable def c4931M : Machine 4 := unpackMachine4 8987431497
noncomputable def c4931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c34ffc03c4c0d33c0ff000c0c303cc0cfc
noncomputable def c4931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33c3f20f340320cc800e
noncomputable def c4931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c4931tl c4931tr
noncomputable def c4931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4931t⟩
theorem c4931tl_closed : every (GhostNGram.checkLocal c4931M c4931S 1) c4931tl.values = true := by
  decide +kernel
theorem c4931tr_closed : every (GhostNGram.checkLocal c4931M c4931S 1) c4931tr.values = true := by
  decide +kernel
theorem c4931t_closed : every (GhostNGram.checkLocal c4931M c4931S 1) c4931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c4931tl c4931tr (by decide +kernel) c4931tl_closed c4931tr_closed
noncomputable def c4931 : VerifiedNonhalting4 := ⟨c4931M,
  GhostNGram.check_neverHalts c4931M c4931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4931t_closed)⟩
noncomputable def c4932M : Machine 4 := unpackMachine4 8997031497
noncomputable def c4932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d33f0ffc03c4cf000c0c303cc0ff0
noncomputable def c4932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33c3f203343cd0cc803e
noncomputable def c4932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c4932tl c4932tr
noncomputable def c4932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4932t⟩
theorem c4932tl_closed : every (GhostNGram.checkLocal c4932M c4932S 1) c4932tl.values = true := by
  decide +kernel
theorem c4932tr_closed : every (GhostNGram.checkLocal c4932M c4932S 1) c4932tr.values = true := by
  decide +kernel
theorem c4932t_closed : every (GhostNGram.checkLocal c4932M c4932S 1) c4932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c4932tl c4932tr (by decide +kernel) c4932tl_closed c4932tr_closed
noncomputable def c4932 : VerifiedNonhalting4 := ⟨c4932M,
  GhostNGram.check_neverHalts c4932M c4932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4932t_closed)⟩
noncomputable def c4933M : Machine 4 := unpackMachine4 9000231497
noncomputable def c4933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0fc803e03f80f100c0cfc30c4c0d
noncomputable def c4933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4933t⟩
theorem c4933t_closed : every (GhostNGram.checkLocal c4933M c4933S 1) c4933t.values = true := by
  decide +kernel
noncomputable def c4933 : VerifiedNonhalting4 := ⟨c4933M,
  GhostNGram.check_neverHalts c4933M c4933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4933t_closed)⟩
noncomputable def c4934M : Machine 4 := unpackMachine4 9013031497
noncomputable def c4934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03c3f200fbf0f30340f10fc4cfc00c00f03ff0f0d
noncomputable def c4934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4934t⟩
theorem c4934t_closed : every (GhostNGram.checkLocal c4934M c4934S 1) c4934t.values = true := by
  decide +kernel
noncomputable def c4934 : VerifiedNonhalting4 := ⟨c4934M,
  GhostNGram.check_neverHalts c4934M c4934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4934t_closed)⟩
noncomputable def c4935M : Machine 4 := unpackMachine4 9016231497
noncomputable def c4935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc803e03c403033f0c0d
noncomputable def c4935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4935t⟩
theorem c4935t_closed : every (GhostNGram.checkLocal c4935M c4935S 1) c4935t.values = true := by
  decide +kernel
noncomputable def c4935 : VerifiedNonhalting4 := ⟨c4935M,
  GhostNGram.check_neverHalts c4935M c4935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4935t_closed)⟩
noncomputable def c4936M : Machine 4 := unpackMachine4 9089839497
noncomputable def c4936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0dc0c40f10034cfc00c0c3cf0f0031
noncomputable def c4936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff00c00f303c3f203c8cf2f3c8003
noncomputable def c4936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c4936tl c4936tr
noncomputable def c4936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4936t⟩
theorem c4936tl_closed : every (GhostNGram.checkLocal c4936M c4936S 1) c4936tl.values = true := by
  decide +kernel
theorem c4936tr_closed : every (GhostNGram.checkLocal c4936M c4936S 1) c4936tr.values = true := by
  decide +kernel
theorem c4936t_closed : every (GhostNGram.checkLocal c4936M c4936S 1) c4936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c4936tl c4936tr (by decide +kernel) c4936tl_closed c4936tr_closed
noncomputable def c4936 : VerifiedNonhalting4 := ⟨c4936M,
  GhostNGram.check_neverHalts c4936M c4936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4936t_closed)⟩
noncomputable def c4937M : Machine 4 := unpackMachine4 9153839497
noncomputable def c4937tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe0031d14f1e001ba4d0000000ca0400031d62819ad0000e874003b1d68948f2600036c1789800058c000000006016838000180000e000e25238980005ec
noncomputable def c4937tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x78818ee5b01e20dd31cc078800060f0000063ac7f1358074c239af0000e748f1c001b9d200000194e080003ac53823c7800326eb1358000403
noncomputable def c4937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2659658498946) c4937tl c4937tr
noncomputable def c4937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xdb1d6031c00300018000), (unpackWindows 10 3 5 0xf1e1e389af11c4d78980f1c4d735a00038000), c4937t⟩
theorem c4937tl_closed : every (GhostNGram.checkLocal c4937M c4937S 2) c4937tl.values = true := by
  decide +kernel
theorem c4937tr_closed : every (GhostNGram.checkLocal c4937M c4937S 2) c4937tr.values = true := by
  decide +kernel
theorem c4937t_closed : every (GhostNGram.checkLocal c4937M c4937S 2) c4937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2659658498946) c4937tl c4937tr (by decide +kernel) c4937tl_closed c4937tr_closed
noncomputable def c4937 : VerifiedNonhalting4 := ⟨c4937M,
  GhostNGram.check_neverHalts c4937M c4937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4937t_closed)⟩
noncomputable def c4938M : Machine 4 := unpackMachine4 9217839497
noncomputable def c4938tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc914e08003800a63d00000194e080000003281000000006000038003794000ea649e500002992281
noncomputable def c4938tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1de053292df480000a2b3be8002a0cc077800050fa210000100e1440000403a428000100c000014c91f
noncomputable def c4938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1134945108995) c4938tl c4938tr
noncomputable def c4938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x2992029800280018000), (unpackWindows 9 3 5 0x52143be8fa40077c288a21084200038000), c4938t⟩
theorem c4938tl_closed : every (GhostNGram.checkLocal c4938M c4938S 2) c4938tl.values = true := by
  decide +kernel
theorem c4938tr_closed : every (GhostNGram.checkLocal c4938M c4938S 2) c4938tr.values = true := by
  decide +kernel
theorem c4938t_closed : every (GhostNGram.checkLocal c4938M c4938S 2) c4938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1134945108995) c4938tl c4938tr (by decide +kernel) c4938tl_closed c4938tr_closed
noncomputable def c4938 : VerifiedNonhalting4 := ⟨c4938M,
  GhostNGram.check_neverHalts c4938M c4938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4938t_closed)⟩
noncomputable def c4939M : Machine 4 := unpackMachine4 9345839497
noncomputable def c4939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff03c0f20fcbc0300c40f100c0c3c33f0c0d
noncomputable def c4939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4939t⟩
theorem c4939t_closed : every (GhostNGram.checkLocal c4939M c4939S 1) c4939t.values = true := by
  decide +kernel
noncomputable def c4939 : VerifiedNonhalting4 := ⟨c4939M,
  GhostNGram.check_neverHalts c4939M c4939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4939t_closed)⟩
noncomputable def c4940M : Machine 4 := unpackMachine4 9409839497
noncomputable def c4940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff03c0f20fcbc0300c40f100c0c3c33f0c0d
noncomputable def c4940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4940t⟩
theorem c4940t_closed : every (GhostNGram.checkLocal c4940M c4940S 1) c4940t.values = true := by
  decide +kernel
noncomputable def c4940 : VerifiedNonhalting4 := ⟨c4940M,
  GhostNGram.check_neverHalts c4940M c4940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4940t_closed)⟩
noncomputable def c4941M : Machine 4 := unpackMachine4 9537839497
noncomputable def c4941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff00c3f2000c00f30340f10034cfc00c0c3c00c40f2
noncomputable def c4941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4941t⟩
theorem c4941t_closed : every (GhostNGram.checkLocal c4941M c4941S 1) c4941t.values = true := by
  decide +kernel
noncomputable def c4941 : VerifiedNonhalting4 := ⟨c4941M,
  GhostNGram.check_neverHalts c4941M c4941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4941t_closed)⟩
noncomputable def c4942M : Machine 4 := unpackMachine4 9665839497
noncomputable def c4942tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c4942tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0d3c340f10034c0d3ff3ffcfcf0cfcf3f0031
noncomputable def c4942tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c4942tll c4942tlr
noncomputable def c4942trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c330ccc0f20fc80330f34fcd0334ccdf337fcd
noncomputable def c4942trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf303fc0ff3cfff3003c30f
noncomputable def c4942tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c4942trl c4942trr
noncomputable def c4942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c4942tl c4942tr
noncomputable def c4942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c4942t⟩
theorem c4942tll_closed : every (GhostNGram.checkLocal c4942M c4942S 1) c4942tll.values = true := by
  decide +kernel
theorem c4942tlr_closed : every (GhostNGram.checkLocal c4942M c4942S 1) c4942tlr.values = true := by
  decide +kernel
theorem c4942tl_closed : every (GhostNGram.checkLocal c4942M c4942S 1) c4942tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c4942tll c4942tlr (by decide +kernel) c4942tll_closed c4942tlr_closed
theorem c4942trl_closed : every (GhostNGram.checkLocal c4942M c4942S 1) c4942trl.values = true := by
  decide +kernel
theorem c4942trr_closed : every (GhostNGram.checkLocal c4942M c4942S 1) c4942trr.values = true := by
  decide +kernel
theorem c4942tr_closed : every (GhostNGram.checkLocal c4942M c4942S 1) c4942tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c4942trl c4942trr (by decide +kernel) c4942trl_closed c4942trr_closed
theorem c4942t_closed : every (GhostNGram.checkLocal c4942M c4942S 1) c4942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c4942tl c4942tr (by decide +kernel) c4942tl_closed c4942tr_closed
noncomputable def c4942 : VerifiedNonhalting4 := ⟨c4942M,
  GhostNGram.check_neverHalts c4942M c4942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4942t_closed)⟩
noncomputable def c4943M : Machine 4 := unpackMachine4 9793839497
noncomputable def c4943tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe00214d4003de145350000000ca04000215228100014548a05b978000ba06e5e0bc2f40003a152694000000006000038003694000f4549a51b97c2f0bd0
noncomputable def c4943tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1da0bc299c076c2f0a6700010a2a47c076810accb01db0a2b32cedcde147aa01da000103c0002a453823b73785e0f400000653823b720021ea8000010a91f
noncomputable def c4943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021262788669) c4943tl c4943tr
noncomputable def c4943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbc2e005ef0a515242a50bc0178428a021400200018000), (unpackWindows 4 3 5 0x3b7203b40038000), c4943t⟩
theorem c4943tl_closed : every (GhostNGram.checkLocal c4943M c4943S 2) c4943tl.values = true := by
  decide +kernel
theorem c4943tr_closed : every (GhostNGram.checkLocal c4943M c4943S 2) c4943tr.values = true := by
  decide +kernel
theorem c4943t_closed : every (GhostNGram.checkLocal c4943M c4943S 2) c4943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021262788669) c4943tl c4943tr (by decide +kernel) c4943tl_closed c4943tr_closed
noncomputable def c4943 : VerifiedNonhalting4 := ⟨c4943M,
  GhostNGram.check_neverHalts c4943M c4943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4943t_closed)⟩
noncomputable def c4944M : Machine 4 := unpackMachine4 9857839497
noncomputable def c4944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c00f303cc330fc8033f0cfc0d0034c0d00c403030f0cfc03c40f2
noncomputable def c4944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4944t⟩
theorem c4944t_closed : every (GhostNGram.checkLocal c4944M c4944S 1) c4944t.values = true := by
  decide +kernel
noncomputable def c4944 : VerifiedNonhalting4 := ⟨c4944M,
  GhostNGram.check_neverHalts c4944M c4944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4944t_closed)⟩
noncomputable def c4945M : Machine 4 := unpackMachine4 9985839497
noncomputable def c4945t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff03c0f20fcbc3300c40f100c0c3c33f0c0d
noncomputable def c4945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c4945t⟩
theorem c4945t_closed : every (GhostNGram.checkLocal c4945M c4945S 1) c4945t.values = true := by
  decide +kernel
noncomputable def c4945 : VerifiedNonhalting4 := ⟨c4945M,
  GhostNGram.check_neverHalts c4945M c4945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4945t_closed)⟩
noncomputable def c4946M : Machine 4 := unpackMachine4 10049839497
noncomputable def c4946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f340f13034f0d33f0ffc00c0c3c3cf0031
noncomputable def c4946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f0c3ff0ff3cfff30fcbc33fccc00f
noncomputable def c4946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c4946tl c4946tr
noncomputable def c4946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4946t⟩
theorem c4946tl_closed : every (GhostNGram.checkLocal c4946M c4946S 1) c4946tl.values = true := by
  decide +kernel
theorem c4946tr_closed : every (GhostNGram.checkLocal c4946M c4946S 1) c4946tr.values = true := by
  decide +kernel
theorem c4946t_closed : every (GhostNGram.checkLocal c4946M c4946S 1) c4946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c4946tl c4946tr (by decide +kernel) c4946tl_closed c4946tr_closed
noncomputable def c4946 : VerifiedNonhalting4 := ⟨c4946M,
  GhostNGram.check_neverHalts c4946M c4946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4946t_closed)⟩
noncomputable def c4947M : Machine 4 := unpackMachine4 10177839497
noncomputable def c4947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f200ccf0d303430d03c8ffc00c4f3c00c0c3c33f00f1
noncomputable def c4947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fff3003fcf3fccc0f30fcfc0f
noncomputable def c4947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c4947tl c4947tr
noncomputable def c4947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4947t⟩
theorem c4947tl_closed : every (GhostNGram.checkLocal c4947M c4947S 1) c4947tl.values = true := by
  decide +kernel
theorem c4947tr_closed : every (GhostNGram.checkLocal c4947M c4947S 1) c4947tr.values = true := by
  decide +kernel
theorem c4947t_closed : every (GhostNGram.checkLocal c4947M c4947S 1) c4947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c4947tl c4947tr (by decide +kernel) c4947tl_closed c4947tr_closed
noncomputable def c4947 : VerifiedNonhalting4 := ⟨c4947M,
  GhostNGram.check_neverHalts c4947M c4947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4947t_closed)⟩
noncomputable def c4948M : Machine 4 := unpackMachine4 9153855497
noncomputable def c4948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7cfc03c70f130f3c3c00c0c30f0c0cfc
noncomputable def c4948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03cff2ffcbc03c0c83f2c3f4cfdf3f73f2
noncomputable def c4948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c4948tl c4948tr
noncomputable def c4948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4948t⟩
theorem c4948tl_closed : every (GhostNGram.checkLocal c4948M c4948S 1) c4948tl.values = true := by
  decide +kernel
theorem c4948tr_closed : every (GhostNGram.checkLocal c4948M c4948S 1) c4948tr.values = true := by
  decide +kernel
theorem c4948t_closed : every (GhostNGram.checkLocal c4948M c4948S 1) c4948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c4948tl c4948tr (by decide +kernel) c4948tl_closed c4948tr_closed
noncomputable def c4948 : VerifiedNonhalting4 := ⟨c4948M,
  GhostNGram.check_neverHalts c4948M c4948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4948t_closed)⟩
noncomputable def c4949M : Machine 4 := unpackMachine4 9217855497
noncomputable def c4949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c70f130f4cfc00c3c30f0f3cfc
noncomputable def c4949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000f003f00cff2f3f43f2cfcbff2
noncomputable def c4949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c4949tl c4949tr
noncomputable def c4949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4949t⟩
theorem c4949tl_closed : every (GhostNGram.checkLocal c4949M c4949S 1) c4949tl.values = true := by
  decide +kernel
theorem c4949tr_closed : every (GhostNGram.checkLocal c4949M c4949S 1) c4949tr.values = true := by
  decide +kernel
theorem c4949t_closed : every (GhostNGram.checkLocal c4949M c4949S 1) c4949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c4949tl c4949tr (by decide +kernel) c4949tl_closed c4949tr_closed
noncomputable def c4949 : VerifiedNonhalting4 := ⟨c4949M,
  GhostNGram.check_neverHalts c4949M c4949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4949t_closed)⟩
noncomputable def c4950M : Machine 4 := unpackMachine4 9537855497
noncomputable def c4950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4cfc03c4c3c00c0c30f0c3c3c
noncomputable def c4950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fc03303fcfdf0f40fd33f43f2
noncomputable def c4950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c4950tl c4950tr
noncomputable def c4950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4950t⟩
theorem c4950tl_closed : every (GhostNGram.checkLocal c4950M c4950S 1) c4950tl.values = true := by
  decide +kernel
theorem c4950tr_closed : every (GhostNGram.checkLocal c4950M c4950S 1) c4950tr.values = true := by
  decide +kernel
theorem c4950t_closed : every (GhostNGram.checkLocal c4950M c4950S 1) c4950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c4950tl c4950tr (by decide +kernel) c4950tl_closed c4950tr_closed
noncomputable def c4950 : VerifiedNonhalting4 := ⟨c4950M,
  GhostNGram.check_neverHalts c4950M c4950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4950t_closed)⟩
noncomputable def c4951M : Machine 4 := unpackMachine4 9793855497
noncomputable def c4951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03fc3233f7cfd0fc80f130f7c3c00c3c3033f3c3d
noncomputable def c4951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4951t⟩
theorem c4951t_closed : every (GhostNGram.checkLocal c4951M c4951S 1) c4951t.values = true := by
  decide +kernel
noncomputable def c4951 : VerifiedNonhalting4 := ⟨c4951M,
  GhostNGram.check_neverHalts c4951M c4951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4951t_closed)⟩
noncomputable def c4952M : Machine 4 := unpackMachine4 10177855497
noncomputable def c4952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf7cfc03c4c3df3c3c3c00c3c3033c0cfc
noncomputable def c4952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c3f2f0cfc0f0ff4ffdfcf4cfdf3f7ffd
noncomputable def c4952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c4952tl c4952tr
noncomputable def c4952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4952t⟩
theorem c4952tl_closed : every (GhostNGram.checkLocal c4952M c4952S 1) c4952tl.values = true := by
  decide +kernel
theorem c4952tr_closed : every (GhostNGram.checkLocal c4952M c4952S 1) c4952tr.values = true := by
  decide +kernel
theorem c4952t_closed : every (GhostNGram.checkLocal c4952M c4952S 1) c4952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c4952tl c4952tr (by decide +kernel) c4952tl_closed c4952tr_closed
noncomputable def c4952 : VerifiedNonhalting4 := ⟨c4952M,
  GhostNGram.check_neverHalts c4952M c4952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4952t_closed)⟩
noncomputable def c4953M : Machine 4 := unpackMachine4 8968263497
noncomputable def c4953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f70f100f703d30c7c3100c0cfcf3f00f1
noncomputable def c4953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc338ccef33bff20fcb3f23fc80ce
noncomputable def c4953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c4953tl c4953tr
noncomputable def c4953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4953t⟩
theorem c4953tl_closed : every (GhostNGram.checkLocal c4953M c4953S 1) c4953tl.values = true := by
  decide +kernel
theorem c4953tr_closed : every (GhostNGram.checkLocal c4953M c4953S 1) c4953tr.values = true := by
  decide +kernel
theorem c4953t_closed : every (GhostNGram.checkLocal c4953M c4953S 1) c4953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c4953tl c4953tr (by decide +kernel) c4953tl_closed c4953tr_closed
noncomputable def c4953 : VerifiedNonhalting4 := ⟨c4953M,
  GhostNGram.check_neverHalts c4953M c4953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4953t_closed)⟩
noncomputable def c4954M : Machine 4 := unpackMachine4 8971463497
noncomputable def c4954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f70f130f7c3df3f3c3100c0c3033f00f1
noncomputable def c4954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc038ccef338ff200c83f2cfcbff2
noncomputable def c4954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c4954tl c4954tr
noncomputable def c4954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c4954t⟩
theorem c4954tl_closed : every (GhostNGram.checkLocal c4954M c4954S 1) c4954tl.values = true := by
  decide +kernel
theorem c4954tr_closed : every (GhostNGram.checkLocal c4954M c4954S 1) c4954tr.values = true := by
  decide +kernel
theorem c4954t_closed : every (GhostNGram.checkLocal c4954M c4954S 1) c4954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c4954tl c4954tr (by decide +kernel) c4954tl_closed c4954tr_closed
noncomputable def c4954 : VerifiedNonhalting4 := ⟨c4954M,
  GhostNGram.check_neverHalts c4954M c4954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4954t_closed)⟩
noncomputable def c4955M : Machine 4 := unpackMachine4 8987463497
noncomputable def c4955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff130f7f3103c7cf133f0ffc00c0c303cc3c31
noncomputable def c4955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccf0c38cce03f40320fc8fce
noncomputable def c4955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c4955tl c4955tr
noncomputable def c4955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c4955t⟩
theorem c4955tl_closed : every (GhostNGram.checkLocal c4955M c4955S 1) c4955tl.values = true := by
  decide +kernel
theorem c4955tr_closed : every (GhostNGram.checkLocal c4955M c4955S 1) c4955tr.values = true := by
  decide +kernel
theorem c4955t_closed : every (GhostNGram.checkLocal c4955M c4955S 1) c4955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c4955tl c4955tr (by decide +kernel) c4955tl_closed c4955tr_closed
noncomputable def c4955 : VerifiedNonhalting4 := ⟨c4955M,
  GhostNGram.check_neverHalts c4955M c4955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4955t_closed)⟩
noncomputable def c4956M : Machine 4 := unpackMachine4 9000263497
noncomputable def c4956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3f233fbcfe03c4c3d00c0cfcf0c7c3d
noncomputable def c4956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4956t⟩
theorem c4956t_closed : every (GhostNGram.checkLocal c4956M c4956S 1) c4956t.values = true := by
  decide +kernel
noncomputable def c4956 : VerifiedNonhalting4 := ⟨c4956M,
  GhostNGram.check_neverHalts c4956M c4956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4956t_closed)⟩
noncomputable def c4957M : Machine 4 := unpackMachine4 9003463497
noncomputable def c4957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33fbcfe0fcbcfdf0cbc3ef0f40f130f4cfc00c3c30f0c4cfd
noncomputable def c4957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c4957t⟩
theorem c4957t_closed : every (GhostNGram.checkLocal c4957M c4957S 1) c4957t.values = true := by
  decide +kernel
noncomputable def c4957 : VerifiedNonhalting4 := ⟨c4957M,
  GhostNGram.check_neverHalts c4957M c4957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c4957t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
