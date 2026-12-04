import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c2926M : Machine 4 := unpackMachine4 15374639437
noncomputable def c2926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2f3343f23034cf1f3c4ccd03c7cfc30c7c3c00c3c3033f30f1
noncomputable def c2926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30fffcfc0ffccff03f0cfcf3fff3b3ce3f3b0ceffc80ce0f3803f
noncomputable def c2926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2926tl c2926tr
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2926t⟩
theorem c2926tl_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tl.values = true := by
  decide +kernel
theorem c2926tr_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tr.values = true := by
  decide +kernel
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2926tl c2926tr (by decide +kernel) c2926tl_closed c2926tr_closed
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 15397039437
noncomputable def c2927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4cfc00c3c30f0f3cfc
noncomputable def c2927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcffef3343f20ffbffe
noncomputable def c2927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2927tl c2927tr
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2927t⟩
theorem c2927tl_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tl.values = true := by
  decide +kernel
theorem c2927tr_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tr.values = true := by
  decide +kernel
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2927tl c2927tr (by decide +kernel) c2927tl_closed c2927tr_closed
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 15400239437
noncomputable def c2928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcffe0fc83fefff8ccd33c7cf133f0030f0c3c3c03c7ccd
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2928t⟩
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928t.values = true := by
  decide +kernel
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 15403439437
noncomputable def c2929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbcf13337ccd33f00f100c3c30f0f0cf1
noncomputable def c2929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffff833f3cfc3fef0f8cfef3f8ffe
noncomputable def c2929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2929tl c2929tr
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2929t⟩
theorem c2929tl_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tl.values = true := by
  decide +kernel
theorem c2929tr_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tr.values = true := by
  decide +kernel
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2929tl c2929tr (by decide +kernel) c2929tl_closed c2929tr_closed
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 15406639437
noncomputable def c2930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3343f2f3c7c0d3337c3103c7c3c00c3c3033f0cf1
noncomputable def c2930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc33f3cfff3ffff8c3ff3f83fe3ffbc3f
noncomputable def c2930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2930tl c2930tr
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2930t⟩
theorem c2930tl_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tl.values = true := by
  decide +kernel
theorem c2930tr_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930tr.values = true := by
  decide +kernel
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2930tl c2930tr (by decide +kernel) c2930tl_closed c2930tr_closed
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 15413039437
noncomputable def c2931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf13ff3ffc03c4cfcf3f03f000c3c30f0f03fc
noncomputable def c2931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcffefff833ff3343f23fc7ff133343fe
noncomputable def c2931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2931tl c2931tr
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2931t⟩
theorem c2931tl_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tl.values = true := by
  decide +kernel
theorem c2931tr_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931tr.values = true := by
  decide +kernel
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2931tl c2931tr (by decide +kernel) c2931tl_closed c2931tr_closed
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 15419439437
noncomputable def c2932tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7ffc03c4cf133f3cfc00c3c30f0f0ffc
noncomputable def c2932tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffffe0cfcf3f0fc83feffc4ccdf334ffe
noncomputable def c2932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2932tl c2932tr
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2932t⟩
theorem c2932tl_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tl.values = true := by
  decide +kernel
theorem c2932tr_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932tr.values = true := by
  decide +kernel
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 1) c2932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2932tl c2932tr (by decide +kernel) c2932tl_closed c2932tr_closed
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 16641839437
noncomputable def c2933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc3f233cbcf20cfc0f13337c3c00c3c3033f3ccd
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2933t⟩
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  decide +kernel
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 18305839437
noncomputable def c2934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffcf3f0ffcfcf033c3cf0cfcffc3cf03fc3f3000c3c3033c3c3c
noncomputable def c2934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3fff0fcc33f0c33f0c0ffcd0fc83cd3337ccd3f34cc3
noncomputable def c2934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2934tl c2934tr
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2934t⟩
theorem c2934tl_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tl.values = true := by
  decide +kernel
theorem c2934tr_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tr.values = true := by
  decide +kernel
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2934tl c2934tr (by decide +kernel) c2934tl_closed c2934tr_closed
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 18369839437
noncomputable def c2935tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c2935tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37c0d0c34f0d03c400d3ff3ffc00c4c0d
noncomputable def c2935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2935tll c2935tlr
noncomputable def c2935trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0cc03f00cf0303c83f2f334fcdff34003
noncomputable def c2935trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03ff30cfc3ff0cc3f
noncomputable def c2935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c2935trl c2935trr
noncomputable def c2935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2935tl c2935tr
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2935t⟩
theorem c2935tll_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tll.values = true := by
  decide +kernel
theorem c2935tlr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tlr.values = true := by
  decide +kernel
theorem c2935tl_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2935tll c2935tlr (by decide +kernel) c2935tll_closed c2935tlr_closed
theorem c2935trl_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935trl.values = true := by
  decide +kernel
theorem c2935trr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935trr.values = true := by
  decide +kernel
theorem c2935tr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c2935trl c2935trr (by decide +kernel) c2935trl_closed c2935trr_closed
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2935tl c2935tr (by decide +kernel) c2935tl_closed c2935tr_closed
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 18945839437
noncomputable def c2936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00c3c30f0f3cfc
noncomputable def c2936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccf33337ccd0fcbcf3
noncomputable def c2936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2936tl c2936tr
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2936t⟩
theorem c2936tl_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tl.values = true := by
  decide +kernel
theorem c2936tr_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936tr.values = true := by
  decide +kernel
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2936tl c2936tr (by decide +kernel) c2936tl_closed c2936tr_closed
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 19009839437
noncomputable def c2937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf13334ffc33f3cfcfff3ff0f0f3f3000c3c30f3c3f3c
noncomputable def c2937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f3fcfff30cfc33333cffcd0f34fcd0fcbcf3
noncomputable def c2937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2937tl c2937tr
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2937t⟩
theorem c2937tl_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tl.values = true := by
  decide +kernel
theorem c2937tr_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937tr.values = true := by
  decide +kernel
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2937tl c2937tr (by decide +kernel) c2937tl_closed c2937tr_closed
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 20481839437
noncomputable def c2938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0cfcf0f0f3cfcf3cf0ffc3f3000c3c3003c0c3c
noncomputable def c2938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3fff343f20cfcccdf3340f13ff3ffc0fc4fcd
noncomputable def c2938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2938tl c2938tr
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2938t⟩
theorem c2938tl_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tl.values = true := by
  decide +kernel
theorem c2938tr_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938tr.values = true := by
  decide +kernel
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 1) c2938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2938tl c2938tr (by decide +kernel) c2938tl_closed c2938tr_closed
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 21825839437
noncomputable def c2939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f0ffcf0f3f3c33f3cf00fc3f3000c3c3003c3ff0
noncomputable def c2939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f0fc83030cffccd3f340cd03c43f13337fcd
noncomputable def c2939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2939tl c2939tr
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2939t⟩
theorem c2939tl_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tl.values = true := by
  decide +kernel
theorem c2939tr_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939tr.values = true := by
  decide +kernel
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 1) c2939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2939tl c2939tr (by decide +kernel) c2939tl_closed c2939tr_closed
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 21889839437
noncomputable def c2940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3f3c33f3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c2940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfc3f20c0c33ff334fcd0fc40cd3337fcd
noncomputable def c2940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2940tl c2940tr
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2940t⟩
theorem c2940tl_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tl.values = true := by
  decide +kernel
theorem c2940tr_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tr.values = true := by
  decide +kernel
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2940tl c2940tr (by decide +kernel) c2940tl_closed c2940tr_closed
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 21953839437
noncomputable def c2941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f0ffc3cf3f3c33f3ff030f3f3000c3c30f3c3c3c
noncomputable def c2941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f0fc83030cfcfcdff34ccd03c40cdf3340f2
noncomputable def c2941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2941tl c2941tr
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2941t⟩
theorem c2941tl_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tl.values = true := by
  decide +kernel
theorem c2941tr_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tr.values = true := by
  decide +kernel
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2941tl c2941tr (by decide +kernel) c2941tl_closed c2941tr_closed
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 22017839437
noncomputable def c2942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc40cdfff3cfc3ff00f1fcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c2942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcf3f00fc33ffcfc303030ffcdf334fcd0fc83c3
noncomputable def c2942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2942tl c2942tr
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2942t⟩
theorem c2942tl_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tl.values = true := by
  decide +kernel
theorem c2942tr_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tr.values = true := by
  decide +kernel
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2942tl c2942tr (by decide +kernel) c2942tl_closed c2942tr_closed
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 22145839437
noncomputable def c2943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3f3c33f3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c2943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc3030cfcf3f3f37fcd0334ccdf3343f2
noncomputable def c2943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2943tl c2943tr
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2943t⟩
theorem c2943tl_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tl.values = true := by
  decide +kernel
theorem c2943tr_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943tr.values = true := by
  decide +kernel
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 1) c2943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2943tl c2943tr (by decide +kernel) c2943tl_closed c2943tr_closed
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 22209839437
noncomputable def c2944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff0cfc3cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c2944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f0fc83030cfcfcdff34ccd03c40cdf3340f2
noncomputable def c2944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2944tl c2944tr
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2944t⟩
theorem c2944tl_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tl.values = true := by
  decide +kernel
theorem c2944tr_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944tr.values = true := by
  decide +kernel
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 1) c2944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2944tl c2944tr (by decide +kernel) c2944tl_closed c2944tr_closed
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 22273839437
noncomputable def c2945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f0ffcf0f3f3c33f3f30f3c3c3000c0c303cc3ff0
noncomputable def c2945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f0fc83030cfcfcdff34ccd03c40cdf334032
noncomputable def c2945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2945tl c2945tr
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2945t⟩
theorem c2945tl_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tl.values = true := by
  decide +kernel
theorem c2945tr_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tr.values = true := by
  decide +kernel
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2945tl c2945tr (by decide +kernel) c2945tl_closed c2945tr_closed
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 22337839437
noncomputable def c2946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3f3c33f3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c2946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfc0030c0c33f3f37fcd0334ccdf3343f2
noncomputable def c2946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2946tl c2946tr
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2946t⟩
theorem c2946tl_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tl.values = true := by
  decide +kernel
theorem c2946tr_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tr.values = true := by
  decide +kernel
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2946tl c2946tr (by decide +kernel) c2946tl_closed c2946tr_closed
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 22465839437
noncomputable def c2947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f0ffcf0f3f3c33f3cf03fc3f3000c3c3033c3ff0
noncomputable def c2947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f0fc83330cfc3cd3f34ccd03c40cdf337fcd
noncomputable def c2947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2947tl c2947tr
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2947t⟩
theorem c2947tl_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tl.values = true := by
  decide +kernel
theorem c2947tr_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tr.values = true := by
  decide +kernel
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2947tl c2947tr (by decide +kernel) c2947tl_closed c2947tr_closed
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 22593839437
noncomputable def c2948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f133f3cfc3ff3ff0f0f3f3000c3c30f3c3f3c
noncomputable def c2948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcff20ccc33fff34cf23337ccd3f343f2
noncomputable def c2948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2948tl c2948tr
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2948t⟩
theorem c2948tl_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tl.values = true := by
  decide +kernel
theorem c2948tr_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948tr.values = true := by
  decide +kernel
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 1) c2948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2948tl c2948tr (by decide +kernel) c2948tl_closed c2948tr_closed
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 22657839437
noncomputable def c2949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf10334ffc33f3cfcfff3ff0f0f3f3000c3c30f3c3f3c
noncomputable def c2949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3ff0fc33ffcfc33333cffcdf334fcd0fc8ff3
noncomputable def c2949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2949tl c2949tr
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2949t⟩
theorem c2949tl_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tl.values = true := by
  decide +kernel
theorem c2949tr_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949tr.values = true := by
  decide +kernel
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 1) c2949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2949tl c2949tr (by decide +kernel) c2949tl_closed c2949tr_closed
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 22785839437
noncomputable def c2950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff3ffcfcf0cfcf3f3cf0ffc3f3000c3c3003c3c3c
noncomputable def c2950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfc3f20ccc33ff334fcd0fc40cd3337fcd
noncomputable def c2950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2950tl c2950tr
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2950t⟩
theorem c2950tl_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tl.values = true := by
  decide +kernel
theorem c2950tr_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950tr.values = true := by
  decide +kernel
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 1) c2950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2950tl c2950tr (by decide +kernel) c2950tl_closed c2950tr_closed
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 22849839437
noncomputable def c2951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffcfff3f3c33f3cfcf3c3ff000c3c30fcc3c3c
noncomputable def c2951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc3330cfcf3f3f37fcd0334ccdf3343f2
noncomputable def c2951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2951tl c2951tr
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2951t⟩
theorem c2951tl_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951tl.values = true := by
  decide +kernel
theorem c2951tr_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951tr.values = true := by
  decide +kernel
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 1) c2951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2951tl c2951tr (by decide +kernel) c2951tl_closed c2951tr_closed
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 22913839437
noncomputable def c2952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f0ffc3cf3f3c33f3ff030f3f3000c3c30f3c3c3c
noncomputable def c2952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f0fc83330cfcfcdff34ccd03c40cdf3340f2
noncomputable def c2952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2952tl c2952tr
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2952t⟩
theorem c2952tl_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952tl.values = true := by
  decide +kernel
theorem c2952tr_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952tr.values = true := by
  decide +kernel
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 1) c2952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2952tl c2952tr (by decide +kernel) c2952tl_closed c2952tr_closed
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 22977839437
noncomputable def c2953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f133f3cfc3ff3ff0f0f3f3000c3c30f3c3f3c
noncomputable def c2953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfc0f30fcc33fff343f23337ccd3f34333
noncomputable def c2953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2953tl c2953tr
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2953t⟩
theorem c2953tl_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953tl.values = true := by
  decide +kernel
theorem c2953tr_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953tr.values = true := by
  decide +kernel
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 1) c2953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2953tl c2953tr (by decide +kernel) c2953tl_closed c2953tr_closed
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 23051439437
noncomputable def c2954tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c3c0f3f3f03ffc3fff03c3c3f0f0000c0f030fc0c0f3f0
noncomputable def c2954tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fc3c3f0ff3cffcf030fcfccf03f3c0ccf3333c3ccf33f3c
noncomputable def c2954tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258108) c2954tlll c2954tllr
noncomputable def c2954tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cd3c33400f1c03c430cd0fff0fffc0cff0f3fcfcff3fffc
noncomputable def c2954tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c8ffcdfff3400f2fcf343fcd0cf3733cd3cf373fcd
noncomputable def c2954tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c2954tlrl c2954tlrr
noncomputable def c2954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c2954tll c2954tlr
noncomputable def c2954trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f2f0fcbfcf200fcb03f20f3cb3cf2c33c8ccf2f33c8fcf2
noncomputable def c2954trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333b0f0e33c3bcf0e30c3bc30ec3fc8030ec0c380f0e
noncomputable def c2954trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c2954trll c2954trlr
noncomputable def c2954trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c33f0ccfc033fc0cfcc33fcf338fcce3333bccce0f33bfcce
noncomputable def c2954trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcfc3f3fcfcfcff3fc3cfccf3f3ccfff33f03cffcf3f
noncomputable def c2954trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209727) c2954trrl c2954trrr
noncomputable def c2954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199886) c2954trl c2954trr
noncomputable def c2954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2954tl c2954tr
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2954t⟩
theorem c2954tlll_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tlll.values = true := by
  decide +kernel
theorem c2954tllr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tllr.values = true := by
  decide +kernel
theorem c2954tll_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258108) c2954tlll c2954tllr (by decide +kernel) c2954tlll_closed c2954tllr_closed
theorem c2954tlrl_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tlrl.values = true := by
  decide +kernel
theorem c2954tlrr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tlrr.values = true := by
  decide +kernel
theorem c2954tlr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c2954tlrl c2954tlrr (by decide +kernel) c2954tlrl_closed c2954tlrr_closed
theorem c2954tl_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c2954tll c2954tlr (by decide +kernel) c2954tll_closed c2954tlr_closed
theorem c2954trll_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954trll.values = true := by
  decide +kernel
theorem c2954trlr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954trlr.values = true := by
  decide +kernel
theorem c2954trl_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c2954trll c2954trlr (by decide +kernel) c2954trll_closed c2954trlr_closed
theorem c2954trrl_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954trrl.values = true := by
  decide +kernel
theorem c2954trrr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954trrr.values = true := by
  decide +kernel
theorem c2954trr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209727) c2954trrl c2954trrr (by decide +kernel) c2954trrl_closed c2954trrr_closed
theorem c2954tr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199886) c2954trl c2954trr (by decide +kernel) c2954trl_closed c2954trr_closed
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2954tl c2954tr (by decide +kernel) c2954tl_closed c2954tr_closed
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 23054639437
noncomputable def c2955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdfff00f1f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c2955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3fc0ffcce00fc33f033bcf20fc80f23f37fcd33c8cce
noncomputable def c2955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2955tl c2955tr
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2955t⟩
theorem c2955tl_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tl.values = true := by
  decide +kernel
theorem c2955tr_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955tr.values = true := by
  decide +kernel
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 1) c2955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2955tl c2955tr (by decide +kernel) c2955tl_closed c2955tr_closed
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 23061039437
noncomputable def c2956tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf3fff03c0f0f33cfc3c3fcf0000c3f03000cc3f3f0
noncomputable def c2956tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc03f203338333f3c334f3cd0f3f000f1033c4ffcd
noncomputable def c2956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c2956tl c2956tr
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2956t⟩
theorem c2956tl_closed : every (GhostNGram.checkLocal c2956M c2956S 2) c2956tl.values = true := by
  decide +kernel
theorem c2956tr_closed : every (GhostNGram.checkLocal c2956M c2956S 2) c2956tr.values = true := by
  decide +kernel
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 2) c2956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c2956tl c2956tr (by decide +kernel) c2956tl_closed c2956tr_closed
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
noncomputable def c2957M : Machine 4 := unpackMachine4 23064239437
noncomputable def c2957tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3c3ccf03f3c3c0f0fff0fffc0333c3cfc0fcf0ff3c0f0f0000c3f030fc3c3f3f0
noncomputable def c2957tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc3f3f033380cf200fc8333f0ff3433cd3cf3400f10f3f003313c334ffcd
noncomputable def c2957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c2957tl c2957tr
noncomputable def c2957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2957t⟩
theorem c2957tl_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tl.values = true := by
  decide +kernel
theorem c2957tr_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tr.values = true := by
  decide +kernel
theorem c2957t_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c2957tl c2957tr (by decide +kernel) c2957tl_closed c2957tr_closed
noncomputable def c2957 : VerifiedNonhalting4 := ⟨c2957M,
  GhostNGram.check_neverHalts c2957M c2957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2957t_closed)⟩
noncomputable def c2958M : Machine 4 := unpackMachine4 23077039437
noncomputable def c2958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffcfff0cfc3cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c2958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f33fbcfe0cfc0f20fc8fcd3337ccdff340fe
noncomputable def c2958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2958tl c2958tr
noncomputable def c2958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2958t⟩
theorem c2958tl_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958tl.values = true := by
  decide +kernel
theorem c2958tr_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958tr.values = true := by
  decide +kernel
theorem c2958t_closed : every (GhostNGram.checkLocal c2958M c2958S 1) c2958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2958tl c2958tr (by decide +kernel) c2958tl_closed c2958tr_closed
noncomputable def c2958 : VerifiedNonhalting4 := ⟨c2958M,
  GhostNGram.check_neverHalts c2958M c2958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2958t_closed)⟩
noncomputable def c2959M : Machine 4 := unpackMachine4 23080239437
noncomputable def c2959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0340f13034ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c2959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3ff3f803ff0fc0fe03c83f23f37f0d3337ccdff34cfe
noncomputable def c2959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c2959tl c2959tr
noncomputable def c2959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2959t⟩
theorem c2959tl_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tl.values = true := by
  decide +kernel
theorem c2959tr_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959tr.values = true := by
  decide +kernel
theorem c2959t_closed : every (GhostNGram.checkLocal c2959M c2959S 1) c2959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c2959tl c2959tr (by decide +kernel) c2959tl_closed c2959tr_closed
noncomputable def c2959 : VerifiedNonhalting4 := ⟨c2959M,
  GhostNGram.check_neverHalts c2959M c2959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2959t_closed)⟩
noncomputable def c2960M : Machine 4 := unpackMachine4 23083439437
noncomputable def c2960tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c2960tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf337ffc33f3cfc3ff00f1
noncomputable def c2960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c2960tll c2960tlr
noncomputable def c2960tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfccfefcf80fef3fbc3effc8c3ef3cbc32fcc80f20fc8f3e
noncomputable def c2960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2960tl c2960tr
noncomputable def c2960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2960t⟩
theorem c2960tll_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tll.values = true := by
  decide +kernel
theorem c2960tlr_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tlr.values = true := by
  decide +kernel
theorem c2960tl_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c2960tll c2960tlr (by decide +kernel) c2960tll_closed c2960tlr_closed
theorem c2960tr_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960tr.values = true := by
  decide +kernel
theorem c2960t_closed : every (GhostNGram.checkLocal c2960M c2960S 1) c2960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2960tl c2960tr (by decide +kernel) c2960tl_closed c2960tr_closed
noncomputable def c2960 : VerifiedNonhalting4 := ⟨c2960M,
  GhostNGram.check_neverHalts c2960M c2960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2960t_closed)⟩
noncomputable def c2961M : Machine 4 := unpackMachine4 23086639437
noncomputable def c2961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00f1f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c2961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3ff3f8c3f0cfc3f203fbfcdf334fcd03c8cfe
noncomputable def c2961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2961tl c2961tr
noncomputable def c2961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2961t⟩
theorem c2961tl_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tl.values = true := by
  decide +kernel
theorem c2961tr_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961tr.values = true := by
  decide +kernel
theorem c2961t_closed : every (GhostNGram.checkLocal c2961M c2961S 1) c2961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2961tl c2961tr (by decide +kernel) c2961tl_closed c2961tr_closed
noncomputable def c2961 : VerifiedNonhalting4 := ⟨c2961M,
  GhostNGram.check_neverHalts c2961M c2961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2961t_closed)⟩
noncomputable def c2962M : Machine 4 := unpackMachine4 23093039437
noncomputable def c2962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0ffc33f0f3cfcf3cfc30f03f0ffc3f3000c3c30f3c3c3c
noncomputable def c2962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff3f80fe33f833f03c8fcdff34ccd03c43f1f3343f2
noncomputable def c2962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2962tl c2962tr
noncomputable def c2962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2962t⟩
theorem c2962tl_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tl.values = true := by
  decide +kernel
theorem c2962tr_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962tr.values = true := by
  decide +kernel
theorem c2962t_closed : every (GhostNGram.checkLocal c2962M c2962S 1) c2962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2962tl c2962tr (by decide +kernel) c2962tl_closed c2962tr_closed
noncomputable def c2962 : VerifiedNonhalting4 := ⟨c2962M,
  GhostNGram.check_neverHalts c2962M c2962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2962t_closed)⟩
noncomputable def c2963M : Machine 4 := unpackMachine4 23099439437
noncomputable def c2963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff00f1f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c2963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ffff83fe3ff833f33f83f203fbfcdf334fcd03cbcfe
noncomputable def c2963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2963tl c2963tr
noncomputable def c2963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2963t⟩
theorem c2963tl_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963tl.values = true := by
  decide +kernel
theorem c2963tr_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963tr.values = true := by
  decide +kernel
theorem c2963t_closed : every (GhostNGram.checkLocal c2963M c2963S 1) c2963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2963tl c2963tr (by decide +kernel) c2963tl_closed c2963tr_closed
noncomputable def c2963 : VerifiedNonhalting4 := ⟨c2963M,
  GhostNGram.check_neverHalts c2963M c2963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2963t_closed)⟩
noncomputable def c2964M : Machine 4 := unpackMachine4 24385839437
noncomputable def c2964tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc0cf0f3c03f03cc3f3000c0c30f0c00f0
noncomputable def c2964tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc3cf3f3c30f3c3c0cf00fc
noncomputable def c2964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 60) c2964tll c2964tlr
noncomputable def c2964trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cfcdff343f23337ccd03c43f103343cd
noncomputable def c2964trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0f0c33f3cfccff
noncomputable def c2964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c2964trl c2964trr
noncomputable def c2964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c2964tl c2964tr
noncomputable def c2964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2964t⟩
theorem c2964tll_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tll.values = true := by
  decide +kernel
theorem c2964tlr_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tlr.values = true := by
  decide +kernel
theorem c2964tl_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 60) c2964tll c2964tlr (by decide +kernel) c2964tll_closed c2964tlr_closed
theorem c2964trl_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964trl.values = true := by
  decide +kernel
theorem c2964trr_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964trr.values = true := by
  decide +kernel
theorem c2964tr_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c2964trl c2964trr (by decide +kernel) c2964trl_closed c2964trr_closed
theorem c2964t_closed : every (GhostNGram.checkLocal c2964M c2964S 1) c2964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c2964tl c2964tr (by decide +kernel) c2964tl_closed c2964tr_closed
noncomputable def c2964 : VerifiedNonhalting4 := ⟨c2964M,
  GhostNGram.check_neverHalts c2964M c2964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2964t_closed)⟩
noncomputable def c2965M : Machine 4 := unpackMachine4 24705839437
noncomputable def c2965tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c4ccd3ff0cfcf3f3ffcf0f3cf0ffc033000c3c30fcc3f3c
noncomputable def c2965tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfc3c30cfc3f23f37fcd030ff3f
noncomputable def c2965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2965tl c2965tr
noncomputable def c2965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2965t⟩
theorem c2965tl_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965tl.values = true := by
  decide +kernel
theorem c2965tr_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965tr.values = true := by
  decide +kernel
theorem c2965t_closed : every (GhostNGram.checkLocal c2965M c2965S 1) c2965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2965tl c2965tr (by decide +kernel) c2965tl_closed c2965tr_closed
noncomputable def c2965 : VerifiedNonhalting4 := ⟨c2965M,
  GhostNGram.check_neverHalts c2965M c2965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2965t_closed)⟩
noncomputable def c2966M : Machine 4 := unpackMachine4 24769839437
noncomputable def c2966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333433103c4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c2966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfc0c30f0c0f23f37fcd0fc8f3f
noncomputable def c2966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2966tl c2966tr
noncomputable def c2966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2966t⟩
theorem c2966tl_closed : every (GhostNGram.checkLocal c2966M c2966S 1) c2966tl.values = true := by
  decide +kernel
theorem c2966tr_closed : every (GhostNGram.checkLocal c2966M c2966S 1) c2966tr.values = true := by
  decide +kernel
theorem c2966t_closed : every (GhostNGram.checkLocal c2966M c2966S 1) c2966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2966tl c2966tr (by decide +kernel) c2966tl_closed c2966tr_closed
noncomputable def c2966 : VerifiedNonhalting4 := ⟨c2966M,
  GhostNGram.check_neverHalts c2966M c2966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2966t_closed)⟩
noncomputable def c2967M : Machine 4 := unpackMachine4 24833839437
noncomputable def c2967tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c2967tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340f10334ffcfcf0cfcf3f3ffc
noncomputable def c2967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2967tll c2967tlr
noncomputable def c2967trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30fc8303030c0320f34fcdff34332
noncomputable def c2967trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c2967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c2967trl c2967trr
noncomputable def c2967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2967tl c2967tr
noncomputable def c2967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2967t⟩
theorem c2967tll_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967tll.values = true := by
  decide +kernel
theorem c2967tlr_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967tlr.values = true := by
  decide +kernel
theorem c2967tl_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2967tll c2967tlr (by decide +kernel) c2967tll_closed c2967tlr_closed
theorem c2967trl_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967trl.values = true := by
  decide +kernel
theorem c2967trr_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967trr.values = true := by
  decide +kernel
theorem c2967tr_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c2967trl c2967trr (by decide +kernel) c2967trl_closed c2967trr_closed
theorem c2967t_closed : every (GhostNGram.checkLocal c2967M c2967S 1) c2967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2967tl c2967tr (by decide +kernel) c2967tl_closed c2967tr_closed
noncomputable def c2967 : VerifiedNonhalting4 := ⟨c2967M,
  GhostNGram.check_neverHalts c2967M c2967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2967t_closed)⟩
noncomputable def c2968M : Machine 4 := unpackMachine4 25089839437
noncomputable def c2968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd3034f0dfff3cfc3ff00f1fcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c2968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfc3f300fc3f23f37fcd03ccf3f
noncomputable def c2968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2968tl c2968tr
noncomputable def c2968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2968t⟩
theorem c2968tl_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968tl.values = true := by
  decide +kernel
theorem c2968tr_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968tr.values = true := by
  decide +kernel
theorem c2968t_closed : every (GhostNGram.checkLocal c2968M c2968S 1) c2968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2968tl c2968tr (by decide +kernel) c2968tl_closed c2968tr_closed
noncomputable def c2968 : VerifiedNonhalting4 := ⟨c2968M,
  GhostNGram.check_neverHalts c2968M c2968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2968t_closed)⟩
noncomputable def c2969M : Machine 4 := unpackMachine4 25345839437
noncomputable def c2969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd03c43f13ff0cfcf3f3ffcf0f03f0ffc3f3000c3c30f3c3f3c
noncomputable def c2969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfc3f30cfc3f23f37fcd03cff3f
noncomputable def c2969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2969tl c2969tr
noncomputable def c2969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2969t⟩
theorem c2969tl_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969tl.values = true := by
  decide +kernel
theorem c2969tr_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969tr.values = true := by
  decide +kernel
theorem c2969t_closed : every (GhostNGram.checkLocal c2969M c2969S 1) c2969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2969tl c2969tr (by decide +kernel) c2969tl_closed c2969tr_closed
noncomputable def c2969 : VerifiedNonhalting4 := ⟨c2969M,
  GhostNGram.check_neverHalts c2969M c2969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2969t_closed)⟩
noncomputable def c2970M : Machine 4 := unpackMachine4 25409839437
noncomputable def c2970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ccdfff3cfc3ff00f1fcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c2970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fc0ff33fc3ff3cfc3f30cfc3f23f37fcd03cff3f
noncomputable def c2970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2970tl c2970tr
noncomputable def c2970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2970t⟩
theorem c2970tl_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970tl.values = true := by
  decide +kernel
theorem c2970tr_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970tr.values = true := by
  decide +kernel
theorem c2970t_closed : every (GhostNGram.checkLocal c2970M c2970S 1) c2970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2970tl c2970tr (by decide +kernel) c2970tl_closed c2970tr_closed
noncomputable def c2970 : VerifiedNonhalting4 := ⟨c2970M,
  GhostNGram.check_neverHalts c2970M c2970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2970t_closed)⟩
noncomputable def c2971M : Machine 4 := unpackMachine4 25473839437
noncomputable def c2971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3337ccdfff3cfc3ff00f1fcf3ff0f0f3f3000c3c30f3c0cfc
noncomputable def c2971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0ffc33f3cfc0f3ff343f20fcff3f
noncomputable def c2971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2971tl c2971tr
noncomputable def c2971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2971t⟩
theorem c2971tl_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971tl.values = true := by
  decide +kernel
theorem c2971tr_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971tr.values = true := by
  decide +kernel
theorem c2971t_closed : every (GhostNGram.checkLocal c2971M c2971S 1) c2971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2971tl c2971tr (by decide +kernel) c2971tl_closed c2971tr_closed
noncomputable def c2971 : VerifiedNonhalting4 := ⟨c2971M,
  GhostNGram.check_neverHalts c2971M c2971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2971t_closed)⟩
noncomputable def c2972M : Machine 4 := unpackMachine4 3854663437
noncomputable def c2972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7c3103c70f1f0f0cfc00c0c30f0c3cfc
noncomputable def c2972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccec03cff2ffc8cce00c83f2c3f4cfdf3f73f2
noncomputable def c2972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2972tl c2972tr
noncomputable def c2972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2972t⟩
theorem c2972tl_closed : every (GhostNGram.checkLocal c2972M c2972S 1) c2972tl.values = true := by
  decide +kernel
theorem c2972tr_closed : every (GhostNGram.checkLocal c2972M c2972S 1) c2972tr.values = true := by
  decide +kernel
theorem c2972t_closed : every (GhostNGram.checkLocal c2972M c2972S 1) c2972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2972tl c2972tr (by decide +kernel) c2972tl_closed c2972tr_closed
noncomputable def c2972 : VerifiedNonhalting4 := ⟨c2972M,
  GhostNGram.check_neverHalts c2972M c2972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2972t_closed)⟩
noncomputable def c2973M : Machine 4 := unpackMachine4 16654663437
noncomputable def c2973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f1c3c4cfc00c3c30f0f3cfc
noncomputable def c2973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fffc8ccef33b3f2f3f4c320fc8ff2
noncomputable def c2973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2973tl c2973tr
noncomputable def c2973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2973t⟩
theorem c2973tl_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973tl.values = true := by
  decide +kernel
theorem c2973tr_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973tr.values = true := by
  decide +kernel
theorem c2973t_closed : every (GhostNGram.checkLocal c2973M c2973S 1) c2973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2973tl c2973tr (by decide +kernel) c2973tl_closed c2973tr_closed
noncomputable def c2973 : VerifiedNonhalting4 := ⟨c2973M,
  GhostNGram.check_neverHalts c2973M c2973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2973t_closed)⟩
noncomputable def c2974M : Machine 4 := unpackMachine4 2590663437
noncomputable def c2974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df0c40f1c3c4cfc00c3c30f0f3cfc
noncomputable def c2974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff33830f3c3fff2f3f43f23fc8cce
noncomputable def c2974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2974tl c2974tr
noncomputable def c2974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2974t⟩
theorem c2974tl_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974tl.values = true := by
  decide +kernel
theorem c2974tr_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974tr.values = true := by
  decide +kernel
theorem c2974t_closed : every (GhostNGram.checkLocal c2974M c2974S 1) c2974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2974tl c2974tr (by decide +kernel) c2974tl_closed c2974tr_closed
noncomputable def c2974 : VerifiedNonhalting4 := ⟨c2974M,
  GhostNGram.check_neverHalts c2974M c2974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2974t_closed)⟩
noncomputable def c2975M : Machine 4 := unpackMachine4 3870663437
noncomputable def c2975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd03c70f1f0f4cfcf3f0c3c00c3c30f0f3c31
noncomputable def c2975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fcce0c3f30f3fcbff2c3c83f2cfc8cce
noncomputable def c2975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2975tl c2975tr
noncomputable def c2975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2975t⟩
theorem c2975tl_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975tl.values = true := by
  decide +kernel
theorem c2975tr_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975tr.values = true := by
  decide +kernel
theorem c2975t_closed : every (GhostNGram.checkLocal c2975M c2975S 1) c2975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2975tl c2975tr (by decide +kernel) c2975tl_closed c2975tr_closed
noncomputable def c2975 : VerifiedNonhalting4 := ⟨c2975M,
  GhostNGram.check_neverHalts c2975M c2975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2975t_closed)⟩
noncomputable def c2976M : Machine 4 := unpackMachine4 7710663437
noncomputable def c2976tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c3ff000f0f3000c0c30f0c3f30
noncomputable def c2976tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4ffcfcf0cfcf3f3ffc
noncomputable def c2976tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c2976tll c2976tlr
noncomputable def c2976trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03f4cfdf3f4f3dffc4c3df0f7f3d
noncomputable def c2976trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cfce0fc8ccef33bfce
noncomputable def c2976tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2976trl c2976trr
noncomputable def c2976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2976tl c2976tr
noncomputable def c2976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2976t⟩
theorem c2976tll_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tll.values = true := by
  decide +kernel
theorem c2976tlr_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tlr.values = true := by
  decide +kernel
theorem c2976tl_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c2976tll c2976tlr (by decide +kernel) c2976tll_closed c2976tlr_closed
theorem c2976trl_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976trl.values = true := by
  decide +kernel
theorem c2976trr_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976trr.values = true := by
  decide +kernel
theorem c2976tr_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2976trl c2976trr (by decide +kernel) c2976trl_closed c2976trr_closed
theorem c2976t_closed : every (GhostNGram.checkLocal c2976M c2976S 1) c2976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2976tl c2976tr (by decide +kernel) c2976tl_closed c2976tr_closed
noncomputable def c2976 : VerifiedNonhalting4 := ⟨c2976M,
  GhostNGram.check_neverHalts c2976M c2976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2976t_closed)⟩
noncomputable def c2977M : Machine 4 := unpackMachine4 10270663437
noncomputable def c2977tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5d74def7241759654db905d72a6f7240006e5db9d3c5a000163400051ddb9d01e2000da962d58000281000fbdcbb40003ca8eee0000e000e25000000001803c520000600078800048c000f4dcbb400000003281
noncomputable def c2977tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6f72a5f01e202ca8dc0005372a5f000e5951d1800bd37b92e002fbdee4b80004a8ec1f3c5a00164b80006e5438200014760e0800bef725f5002f2a397d400bd3725f500000194e0800bca9b92e
noncomputable def c2977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 100377542089) c2977tl c2977tr
noncomputable def c2977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdee9bdca9b2ca9bdca9b900b2951c00140018000), (unpackWindows 5 3 5 0x1701e278b40038000), c2977t⟩
theorem c2977tl_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977tl.values = true := by
  decide +kernel
theorem c2977tr_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977tr.values = true := by
  decide +kernel
theorem c2977t_closed : every (GhostNGram.checkLocal c2977M c2977S 2) c2977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 100377542089) c2977tl c2977tr (by decide +kernel) c2977tl_closed c2977tr_closed
noncomputable def c2977 : VerifiedNonhalting4 := ⟨c2977M,
  GhostNGram.check_neverHalts c2977M c2977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2977t_closed)⟩
noncomputable def c2978M : Machine 4 := unpackMachine4 14110663437
noncomputable def c2978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3103c7c3df3c3c3c00c3c3033c0cfc
noncomputable def c2978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff33833f3cfc3f20ff4ffdfff4cce
noncomputable def c2978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2978tl c2978tr
noncomputable def c2978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2978t⟩
theorem c2978tl_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978tl.values = true := by
  decide +kernel
theorem c2978tr_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978tr.values = true := by
  decide +kernel
theorem c2978t_closed : every (GhostNGram.checkLocal c2978M c2978S 1) c2978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2978tl c2978tr (by decide +kernel) c2978tl_closed c2978tr_closed
noncomputable def c2978 : VerifiedNonhalting4 := ⟨c2978M,
  GhostNGram.check_neverHalts c2978M c2978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2978t_closed)⟩
noncomputable def c2979M : Machine 4 := unpackMachine4 16670663437
noncomputable def c2979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1f0f4cfc00c3c30f0f3c31
noncomputable def c2979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfccce33cbcf20fcbcce
noncomputable def c2979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2979tl c2979tr
noncomputable def c2979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2979t⟩
theorem c2979tl_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979tl.values = true := by
  decide +kernel
theorem c2979tr_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979tr.values = true := by
  decide +kernel
theorem c2979t_closed : every (GhostNGram.checkLocal c2979M c2979S 1) c2979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2979tl c2979tr (by decide +kernel) c2979tl_closed c2979tr_closed
noncomputable def c2979 : VerifiedNonhalting4 := ⟨c2979M,
  GhostNGram.check_neverHalts c2979M c2979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2979t_closed)⟩
noncomputable def c2980M : Machine 4 := unpackMachine4 20510663437
noncomputable def c2980tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f00f000c3c30fcc3cf0
noncomputable def c2980tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7ffcf0c7cfcfcf00fc33f0ffc
noncomputable def c2980tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c2980tll c2980tlr
noncomputable def c2980trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f7c3df3c43f1ffc7f3d
noncomputable def c2980trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcfce0fc8ccef33bfce
noncomputable def c2980tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2980trl c2980trr
noncomputable def c2980t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2980tl c2980tr
noncomputable def c2980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2980t⟩
theorem c2980tll_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tll.values = true := by
  decide +kernel
theorem c2980tlr_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tlr.values = true := by
  decide +kernel
theorem c2980tl_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c2980tll c2980tlr (by decide +kernel) c2980tll_closed c2980tlr_closed
theorem c2980trl_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980trl.values = true := by
  decide +kernel
theorem c2980trr_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980trr.values = true := by
  decide +kernel
theorem c2980tr_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2980trl c2980trr (by decide +kernel) c2980trl_closed c2980trr_closed
theorem c2980t_closed : every (GhostNGram.checkLocal c2980M c2980S 1) c2980t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2980tl c2980tr (by decide +kernel) c2980tl_closed c2980tr_closed
noncomputable def c2980 : VerifiedNonhalting4 := ⟨c2980M,
  GhostNGram.check_neverHalts c2980M c2980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2980t_closed)⟩
noncomputable def c2981M : Machine 4 := unpackMachine4 21790663437
noncomputable def c2981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc40f1f3c7c313ff3ffcfcc4cfcf0f3f3cf3c0030f0c3f30ffc3cfc
noncomputable def c2981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcfce333bcceff3bffdf3f4ffd03f7c3d3cf7f3d33f43f2
noncomputable def c2981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2981tl c2981tr
noncomputable def c2981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2981t⟩
theorem c2981tl_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981tl.values = true := by
  decide +kernel
theorem c2981tr_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981tr.values = true := by
  decide +kernel
theorem c2981t_closed : every (GhostNGram.checkLocal c2981M c2981S 1) c2981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2981tl c2981tr (by decide +kernel) c2981tl_closed c2981tr_closed
noncomputable def c2981 : VerifiedNonhalting4 := ⟨c2981M,
  GhostNGram.check_neverHalts c2981M c2981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2981t_closed)⟩
noncomputable def c2982M : Machine 4 := unpackMachine4 23070663437
noncomputable def c2982tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3caaeedc01fbb9572e007e9655cc801fbb957320003800389400000000600f14800018001e2000123007e9655cb8
noncomputable def c2982tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xed580b2fd56afe02ef725abf977bdc96affbdef72407880036a58b560000a0400000032813c5a0001635abf8005dc9
noncomputable def c2982tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1017851612) c2982tll c2982tlr
noncomputable def c2982trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ee559360001575ce0800056573823c5a00164b8003cab96f53b57bdcbf5407696555e501dbb9557940000065382
noncomputable def c2982trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e202caadc0769772aaf01dbbdcaabc0004aaeb9f3b5602ee5f8ed5977b97e3b57bdee5f80004ab2b9f
noncomputable def c2982tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 962942790) c2982trl c2982trr
noncomputable def c2982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1019408232405) c2982tl c2982tr
noncomputable def c2982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x6f7b2ef602ef72a9655dee45dca55900b2955c00140018000), (unpackWindows 6 3 5 0x789e2d01da76ac0038000), c2982t⟩
theorem c2982tll_closed : every (GhostNGram.checkLocal c2982M c2982S 2) c2982tll.values = true := by
  decide +kernel
theorem c2982tlr_closed : every (GhostNGram.checkLocal c2982M c2982S 2) c2982tlr.values = true := by
  decide +kernel
theorem c2982tl_closed : every (GhostNGram.checkLocal c2982M c2982S 2) c2982tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1017851612) c2982tll c2982tlr (by decide +kernel) c2982tll_closed c2982tlr_closed
theorem c2982trl_closed : every (GhostNGram.checkLocal c2982M c2982S 2) c2982trl.values = true := by
  decide +kernel
theorem c2982trr_closed : every (GhostNGram.checkLocal c2982M c2982S 2) c2982trr.values = true := by
  decide +kernel
theorem c2982tr_closed : every (GhostNGram.checkLocal c2982M c2982S 2) c2982tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 962942790) c2982trl c2982trr (by decide +kernel) c2982trl_closed c2982trr_closed
theorem c2982t_closed : every (GhostNGram.checkLocal c2982M c2982S 2) c2982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1019408232405) c2982tl c2982tr (by decide +kernel) c2982tl_closed c2982tr_closed
noncomputable def c2982 : VerifiedNonhalting4 := ⟨c2982M,
  GhostNGram.check_neverHalts c2982M c2982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2982t_closed)⟩
noncomputable def c2983M : Machine 4 := unpackMachine4 3886663437
noncomputable def c2983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f7c3103c70f1f0f0cfc00c0c30f0c3cfc
noncomputable def c2983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef03cff2ffc8cfec0c83f2c3f4cfdf3f73f2
noncomputable def c2983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2983tl c2983tr
noncomputable def c2983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2983t⟩
theorem c2983tl_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983tl.values = true := by
  decide +kernel
theorem c2983tr_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983tr.values = true := by
  decide +kernel
theorem c2983t_closed : every (GhostNGram.checkLocal c2983M c2983S 1) c2983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2983tl c2983tr (by decide +kernel) c2983tl_closed c2983tr_closed
noncomputable def c2983 : VerifiedNonhalting4 := ⟨c2983M,
  GhostNGram.check_neverHalts c2983M c2983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2983t_closed)⟩
noncomputable def c2984M : Machine 4 := unpackMachine4 16686663437
noncomputable def c2984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3f0fcbcfdf0c8cfef0f7c3103c7c3c00c3c3033f0cfd
noncomputable def c2984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2984t⟩
theorem c2984t_closed : every (GhostNGram.checkLocal c2984M c2984S 1) c2984t.values = true := by
  decide +kernel
noncomputable def c2984 : VerifiedNonhalting4 := ⟨c2984M,
  GhostNGram.check_neverHalts c2984M c2984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2984t_closed)⟩
noncomputable def c2985M : Machine 4 := unpackMachine4 1342663437
noncomputable def c2985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c7c3df3f3c3103c40fcc3f0c3c00c3c30f0f0cfc
noncomputable def c2985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fcfe0f3f3cf3fcbff2f3f43f2cfc8cfe
noncomputable def c2985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2985tl c2985tr
noncomputable def c2985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2985t⟩
theorem c2985tl_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tl.values = true := by
  decide +kernel
theorem c2985tr_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985tr.values = true := by
  decide +kernel
theorem c2985t_closed : every (GhostNGram.checkLocal c2985M c2985S 1) c2985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2985tl c2985tr (by decide +kernel) c2985tl_closed c2985tr_closed
noncomputable def c2985 : VerifiedNonhalting4 := ⟨c2985M,
  GhostNGram.check_neverHalts c2985M c2985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2985t_closed)⟩
noncomputable def c2986M : Machine 4 := unpackMachine4 2622663437
noncomputable def c2986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c4c3df0f7cfcf0c7c3c00c3c3033f00f1
noncomputable def c2986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fcfe0f3f3cf3fcbff2f3f43f2cfc8cfe
noncomputable def c2986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2986tl c2986tr
noncomputable def c2986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2986t⟩
theorem c2986tl_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986tl.values = true := by
  decide +kernel
theorem c2986tr_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986tr.values = true := by
  decide +kernel
theorem c2986t_closed : every (GhostNGram.checkLocal c2986M c2986S 1) c2986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2986tl c2986tr (by decide +kernel) c2986tl_closed c2986tr_closed
noncomputable def c2986 : VerifiedNonhalting4 := ⟨c2986M,
  GhostNGram.check_neverHalts c2986M c2986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2986t_closed)⟩
noncomputable def c2987M : Machine 4 := unpackMachine4 7742663437
noncomputable def c2987tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c2987tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7ffcf0c7cfc3cf3f3c33f0ffc
noncomputable def c2987tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c2987tll c2987tlr
noncomputable def c2987trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff7f3df3c7ff1f0f4cfd
noncomputable def c2987trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cffe0fc8cfef3fbffe
noncomputable def c2987tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2987trl c2987trr
noncomputable def c2987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2987tl c2987tr
noncomputable def c2987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2987t⟩
theorem c2987tll_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987tll.values = true := by
  decide +kernel
theorem c2987tlr_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987tlr.values = true := by
  decide +kernel
theorem c2987tl_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c2987tll c2987tlr (by decide +kernel) c2987tll_closed c2987tlr_closed
theorem c2987trl_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987trl.values = true := by
  decide +kernel
theorem c2987trr_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987trr.values = true := by
  decide +kernel
theorem c2987tr_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2987trl c2987trr (by decide +kernel) c2987trl_closed c2987trr_closed
theorem c2987t_closed : every (GhostNGram.checkLocal c2987M c2987S 1) c2987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2987tl c2987tr (by decide +kernel) c2987tl_closed c2987tr_closed
noncomputable def c2987 : VerifiedNonhalting4 := ⟨c2987M,
  GhostNGram.check_neverHalts c2987M c2987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2987t_closed)⟩
noncomputable def c2988M : Machine 4 := unpackMachine4 14142663437
noncomputable def c2988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfef3f43f2f3fbc3df0c40f133f0030f0c3c3cf3f0cfd
noncomputable def c2988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2988t⟩
theorem c2988t_closed : every (GhostNGram.checkLocal c2988M c2988S 1) c2988t.values = true := by
  decide +kernel
noncomputable def c2988 : VerifiedNonhalting4 := ⟨c2988M,
  GhostNGram.check_neverHalts c2988M c2988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2988t_closed)⟩
noncomputable def c2989M : Machine 4 := unpackMachine4 15422663437
noncomputable def c2989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fbcfd0fcbcfef0f7c3103c7c3c00c3c3033f0cfd
noncomputable def c2989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2989t⟩
theorem c2989t_closed : every (GhostNGram.checkLocal c2989M c2989S 1) c2989t.values = true := by
  decide +kernel
noncomputable def c2989 : VerifiedNonhalting4 := ⟨c2989M,
  GhostNGram.check_neverHalts c2989M c2989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2989t_closed)⟩
noncomputable def c2990M : Machine 4 := unpackMachine4 16702663437
noncomputable def c2990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fbcfd0fcbcfef0f7c3103c7c3c00c3c3033f0cfd
noncomputable def c2990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2990t⟩
theorem c2990t_closed : every (GhostNGram.checkLocal c2990M c2990S 1) c2990t.values = true := by
  decide +kernel
noncomputable def c2990 : VerifiedNonhalting4 := ⟨c2990M,
  GhostNGram.check_neverHalts c2990M c2990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2990t_closed)⟩
noncomputable def c2991M : Machine 4 := unpackMachine4 20542663437
noncomputable def c2991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c2991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcfe0ffcffff3f43f20fc7c3d33f4cfe
noncomputable def c2991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2991tl c2991tr
noncomputable def c2991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2991t⟩
theorem c2991tl_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991tl.values = true := by
  decide +kernel
theorem c2991tr_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991tr.values = true := by
  decide +kernel
theorem c2991t_closed : every (GhostNGram.checkLocal c2991M c2991S 1) c2991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2991tl c2991tr (by decide +kernel) c2991tl_closed c2991tr_closed
noncomputable def c2991 : VerifiedNonhalting4 := ⟨c2991M,
  GhostNGram.check_neverHalts c2991M c2991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2991t_closed)⟩
noncomputable def c2992M : Machine 4 := unpackMachine4 21822663437
noncomputable def c2992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1f0f7ffcf0c40f133f3cfc00c3c30f0f0ffc
noncomputable def c2992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcfe0ffcffffff43f2f3f43fd3ff4cfe
noncomputable def c2992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2992tl c2992tr
noncomputable def c2992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2992t⟩
theorem c2992tl_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992tl.values = true := by
  decide +kernel
theorem c2992tr_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992tr.values = true := by
  decide +kernel
theorem c2992t_closed : every (GhostNGram.checkLocal c2992M c2992S 1) c2992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2992tl c2992tr (by decide +kernel) c2992tl_closed c2992tr_closed
noncomputable def c2992 : VerifiedNonhalting4 := ⟨c2992M,
  GhostNGram.check_neverHalts c2992M c2992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2992t_closed)⟩
noncomputable def c2993M : Machine 4 := unpackMachine4 78671437
noncomputable def c2993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003ffcbc0ecfcbcfd0fc8ff2c3c7cfc03c7c3c00c3c3033f0cfd
noncomputable def c2993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2993t⟩
theorem c2993t_closed : every (GhostNGram.checkLocal c2993M c2993S 1) c2993t.values = true := by
  decide +kernel
noncomputable def c2993 : VerifiedNonhalting4 := ⟨c2993M,
  GhostNGram.check_neverHalts c2993M c2993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2993t_closed)⟩
noncomputable def c2994M : Machine 4 := unpackMachine4 142671437
noncomputable def c2994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f3f003103c7c3c00c3c3030f0cfc
noncomputable def c2994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033fcbff2f0383f2f3f40f2c3cb3f2
noncomputable def c2994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2994tl c2994tr
noncomputable def c2994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2994t⟩
theorem c2994tl_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tl.values = true := by
  decide +kernel
theorem c2994tr_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994tr.values = true := by
  decide +kernel
theorem c2994t_closed : every (GhostNGram.checkLocal c2994M c2994S 1) c2994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2994tl c2994tr (by decide +kernel) c2994tl_closed c2994tr_closed
noncomputable def c2994 : VerifiedNonhalting4 := ⟨c2994M,
  GhostNGram.check_neverHalts c2994M c2994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2994t_closed)⟩
noncomputable def c2995M : Machine 4 := unpackMachine4 206671437
noncomputable def c2995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fdf0f0cfc00c0c30f0c3cfc
noncomputable def c2995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003ffc8c0ef03b3f2f3f40320fc8ff2
noncomputable def c2995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2995tl c2995tr
noncomputable def c2995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2995t⟩
theorem c2995tl_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995tl.values = true := by
  decide +kernel
theorem c2995tr_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995tr.values = true := by
  decide +kernel
theorem c2995t_closed : every (GhostNGram.checkLocal c2995M c2995S 1) c2995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2995tl c2995tr (by decide +kernel) c2995tl_closed c2995tr_closed
noncomputable def c2995 : VerifiedNonhalting4 := ⟨c2995M,
  GhostNGram.check_neverHalts c2995M c2995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2995t_closed)⟩
noncomputable def c2996M : Machine 4 := unpackMachine4 270671437
noncomputable def c2996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00fc0e000cff20fcb3f2ffc8cfd03c70f133f0030f0c3c3cf3f3cfd
noncomputable def c2996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2996t⟩
theorem c2996t_closed : every (GhostNGram.checkLocal c2996M c2996S 1) c2996t.values = true := by
  decide +kernel
noncomputable def c2996 : VerifiedNonhalting4 := ⟨c2996M,
  GhostNGram.check_neverHalts c2996M c2996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2996t_closed)⟩
noncomputable def c2997M : Machine 4 := unpackMachine4 398671437
noncomputable def c2997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ec00c3f233f7cfd3038cfc03c7c3000c0c30f0f00fd
noncomputable def c2997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2997t⟩
theorem c2997t_closed : every (GhostNGram.checkLocal c2997M c2997S 1) c2997t.values = true := by
  decide +kernel
noncomputable def c2997 : VerifiedNonhalting4 := ⟨c2997M,
  GhostNGram.check_neverHalts c2997M c2997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2997t_closed)⟩
noncomputable def c2998M : Machine 4 := unpackMachine4 526671437
noncomputable def c2998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b00330cbc320fc80f133f7c3c00c3c3033f3cfd
noncomputable def c2998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2998t⟩
theorem c2998t_closed : every (GhostNGram.checkLocal c2998M c2998S 1) c2998t.values = true := by
  decide +kernel
noncomputable def c2998 : VerifiedNonhalting4 := ⟨c2998M,
  GhostNGram.check_neverHalts c2998M c2998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2998t_closed)⟩
noncomputable def c2999M : Machine 4 := unpackMachine4 718671437
noncomputable def c2999tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3f00f1c3c7c3c00c0c30f0c0cfc
noncomputable def c2999tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3033ffc8c0ef03b3f233f7cfd0fc8ff2
noncomputable def c2999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2999tl c2999tr
noncomputable def c2999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2999t⟩
theorem c2999tl_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999tl.values = true := by
  decide +kernel
theorem c2999tr_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999tr.values = true := by
  decide +kernel
theorem c2999t_closed : every (GhostNGram.checkLocal c2999M c2999S 1) c2999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2999tl c2999tr (by decide +kernel) c2999tl_closed c2999tr_closed
noncomputable def c2999 : VerifiedNonhalting4 := ⟨c2999M,
  GhostNGram.check_neverHalts c2999M c2999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2999t_closed)⟩
noncomputable def c3000M : Machine 4 := unpackMachine4 846671437
noncomputable def c3000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cfff2f03b3f230c83f23fc8cfd03c70f133f0030f0c3c3cf3f3cfd
noncomputable def c3000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3000t⟩
theorem c3000t_closed : every (GhostNGram.checkLocal c3000M c3000S 1) c3000t.values = true := by
  decide +kernel
noncomputable def c3000 : VerifiedNonhalting4 := ⟨c3000M,
  GhostNGram.check_neverHalts c3000M c3000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3000t_closed)⟩
noncomputable def c3001M : Machine 4 := unpackMachine4 910671437
noncomputable def c3001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c4cfc00c3c30f0f3cfc
noncomputable def c3001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf03330cfff20fcb3f23fcbc0e
noncomputable def c3001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3001tl c3001tr
noncomputable def c3001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3001t⟩
theorem c3001tl_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001tl.values = true := by
  decide +kernel
theorem c3001tr_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001tr.values = true := by
  decide +kernel
theorem c3001t_closed : every (GhostNGram.checkLocal c3001M c3001S 1) c3001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3001tl c3001tr (by decide +kernel) c3001tl_closed c3001tr_closed
noncomputable def c3001 : VerifiedNonhalting4 := ⟨c3001M,
  GhostNGram.check_neverHalts c3001M c3001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3001t_closed)⟩
noncomputable def c3002M : Machine 4 := unpackMachine4 1166671437
noncomputable def c3002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03b03333cbcf20fc80f133f7c3c00c3c3033f3cfd
noncomputable def c3002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3002t⟩
theorem c3002t_closed : every (GhostNGram.checkLocal c3002M c3002S 1) c3002t.values = true := by
  decide +kernel
noncomputable def c3002 : VerifiedNonhalting4 := ⟨c3002M,
  GhostNGram.check_neverHalts c3002M c3002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3002t_closed)⟩
noncomputable def c3003M : Machine 4 := unpackMachine4 1310671437
noncomputable def c3003tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb033bcb83ce1bcef2e133a0000ca83ce00cef2e1338033bcb801e60001230003800399400000000600f3480001804cd20000600f3a0000ca8
noncomputable def c3003tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf34e7799ec4cd39de67b0f3480199ec4cd200667b0003e7799ec9a660ced390079ef3b4e4002dbcef2e269980004e401e60ced392699ef3b4e4
noncomputable def c3003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1320819080376) c3003tll c3003tlr
noncomputable def c3003trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf36800050e4cda00014380006779dd900000194e080006f3b3829a679de77040798019dd101e6000da9669980036a501e79de77066998019dd1
noncomputable def c3003trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x9a66002a8dc079e76e8279a679dba09c079800aa373cd3bcedd39334ef3b74e3cd20cedd39334833b74e000fbcedd38000676eb1f
noncomputable def c3003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 942913358) c3003trl c3003trr
noncomputable def c3003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c3003tl c3003tr
noncomputable def c3003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x379d833bcef200640018000), (unpackWindows 6 3 5 0x269980f34cd279a40038000), c3003t⟩
theorem c3003tll_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tll.values = true := by
  decide +kernel
theorem c3003tlr_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tlr.values = true := by
  decide +kernel
theorem c3003tl_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1320819080376) c3003tll c3003tlr (by decide +kernel) c3003tll_closed c3003tlr_closed
theorem c3003trl_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003trl.values = true := by
  decide +kernel
theorem c3003trr_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003trr.values = true := by
  decide +kernel
theorem c3003tr_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 942913358) c3003trl c3003trr (by decide +kernel) c3003trl_closed c3003trr_closed
theorem c3003t_closed : every (GhostNGram.checkLocal c3003M c3003S 2) c3003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c3003tl c3003tr (by decide +kernel) c3003tl_closed c3003tr_closed
noncomputable def c3003 : VerifiedNonhalting4 := ⟨c3003M,
  GhostNGram.check_neverHalts c3003M c3003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3003t_closed)⟩
noncomputable def c3004M : Machine 4 := unpackMachine4 7710671437
noncomputable def c3004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c3c33f003c00c0c30f0c0c3c
noncomputable def c3004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303cc0e33f7cfd0fcbc0e
noncomputable def c3004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3004tl c3004tr
noncomputable def c3004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3004t⟩
theorem c3004tl_closed : every (GhostNGram.checkLocal c3004M c3004S 1) c3004tl.values = true := by
  decide +kernel
theorem c3004tr_closed : every (GhostNGram.checkLocal c3004M c3004S 1) c3004tr.values = true := by
  decide +kernel
theorem c3004t_closed : every (GhostNGram.checkLocal c3004M c3004S 1) c3004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3004tl c3004tr (by decide +kernel) c3004tl_closed c3004tr_closed
noncomputable def c3004 : VerifiedNonhalting4 := ⟨c3004M,
  GhostNGram.check_neverHalts c3004M c3004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3004t_closed)⟩
noncomputable def c3005M : Machine 4 := unpackMachine4 8990671437
noncomputable def c3005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc0e303fc32f3f4c320fcbc3d00f4c3d33f0030f0c3c3c03c4cfd
noncomputable def c3005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3005t⟩
theorem c3005t_closed : every (GhostNGram.checkLocal c3005M c3005S 1) c3005t.values = true := by
  decide +kernel
noncomputable def c3005 : VerifiedNonhalting4 := ⟨c3005M,
  GhostNGram.check_neverHalts c3005M c3005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3005t_closed)⟩
noncomputable def c3006M : Machine 4 := unpackMachine4 10270671437
noncomputable def c3006t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf00f0c038003200fcbf00e003f430fc003c7f030000c030303c0f0f0fd
noncomputable def c3006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c3006t⟩
theorem c3006t_closed : every (GhostNGram.checkLocal c3006M c3006S 2) c3006t.values = true := by
  decide +kernel
noncomputable def c3006 : VerifiedNonhalting4 := ⟨c3006M,
  GhostNGram.check_neverHalts c3006M c3006S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3006t_closed)⟩
noncomputable def c3007M : Machine 4 := unpackMachine4 20510671437
noncomputable def c3007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f0fc8cfdf3f7c0ef3f00fc33f0c3c00c3c30f0f00f1
noncomputable def c3007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3007t⟩
theorem c3007t_closed : every (GhostNGram.checkLocal c3007M c3007S 1) c3007t.values = true := by
  decide +kernel
noncomputable def c3007 : VerifiedNonhalting4 := ⟨c3007M,
  GhostNGram.check_neverHalts c3007M c3007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3007t_closed)⟩
noncomputable def c3008M : Machine 4 := unpackMachine4 21790671437
noncomputable def c3008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0383f2303803f33f40f103f7c3c00c3c3033f3cfd
noncomputable def c3008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3008t⟩
theorem c3008t_closed : every (GhostNGram.checkLocal c3008M c3008S 1) c3008t.values = true := by
  decide +kernel
noncomputable def c3008 : VerifiedNonhalting4 := ⟨c3008M,
  GhostNGram.check_neverHalts c3008M c3008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3008t_closed)⟩
noncomputable def c3009M : Machine 4 := unpackMachine4 174671437
noncomputable def c3009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00fcf2f3f4cf20fcb03103c7c3c00c3c3033f0cfd
noncomputable def c3009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3009t⟩
theorem c3009t_closed : every (GhostNGram.checkLocal c3009M c3009S 1) c3009t.values = true := by
  decide +kernel
noncomputable def c3009 : VerifiedNonhalting4 := ⟨c3009M,
  GhostNGram.check_neverHalts c3009M c3009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3009t_closed)⟩
noncomputable def c3010M : Machine 4 := unpackMachine4 238671437
noncomputable def c3010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fdf0f0cfc00c0c30f0c3cfc
noncomputable def c3010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03ffc8c3ef0fb3f2f3f70320fc8ff2
noncomputable def c3010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3010tl c3010tr
noncomputable def c3010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3010t⟩
theorem c3010tl_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010tl.values = true := by
  decide +kernel
theorem c3010tr_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010tr.values = true := by
  decide +kernel
theorem c3010t_closed : every (GhostNGram.checkLocal c3010M c3010S 1) c3010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3010tl c3010tr (by decide +kernel) c3010tl_closed c3010tr_closed
noncomputable def c3010 : VerifiedNonhalting4 := ⟨c3010M,
  GhostNGram.check_neverHalts c3010M c3010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3010t_closed)⟩
noncomputable def c3011M : Machine 4 := unpackMachine4 302671437
noncomputable def c3011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c4cfc00c3c30f0f3cfc
noncomputable def c3011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c003c00fff20fcb3f23fcbc3e
noncomputable def c3011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3011tl c3011tr
noncomputable def c3011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3011t⟩
theorem c3011tl_closed : every (GhostNGram.checkLocal c3011M c3011S 1) c3011tl.values = true := by
  decide +kernel
theorem c3011tr_closed : every (GhostNGram.checkLocal c3011M c3011S 1) c3011tr.values = true := by
  decide +kernel
theorem c3011t_closed : every (GhostNGram.checkLocal c3011M c3011S 1) c3011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3011tl c3011tr (by decide +kernel) c3011tl_closed c3011tr_closed
noncomputable def c3011 : VerifiedNonhalting4 := ⟨c3011M,
  GhostNGram.check_neverHalts c3011M c3011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3011t_closed)⟩
noncomputable def c3012M : Machine 4 := unpackMachine4 430671437
noncomputable def c3012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00ccfdf3f43f2f0f0cfc00c3c3030f00f1
noncomputable def c3012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3012t⟩
theorem c3012t_closed : every (GhostNGram.checkLocal c3012M c3012S 1) c3012t.values = true := by
  decide +kernel
noncomputable def c3012 : VerifiedNonhalting4 := ⟨c3012M,
  GhostNGram.check_neverHalts c3012M c3012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3012t_closed)⟩
noncomputable def c3013M : Machine 4 := unpackMachine4 494671437
noncomputable def c3013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef00fc3233f7cfd0fc80f130f7c3c00c3c3033f3c3d
noncomputable def c3013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3013t⟩
theorem c3013t_closed : every (GhostNGram.checkLocal c3013M c3013S 1) c3013t.values = true := by
  decide +kernel
noncomputable def c3013 : VerifiedNonhalting4 := ⟨c3013M,
  GhostNGram.check_neverHalts c3013M c3013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3013t_closed)⟩
noncomputable def c3014M : Machine 4 := unpackMachine4 558671437
noncomputable def c3014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef00fcfd0fc8c3e33f00f100c3c30f0f0cfd
noncomputable def c3014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3014t⟩
theorem c3014t_closed : every (GhostNGram.checkLocal c3014M c3014S 1) c3014t.values = true := by
  decide +kernel
noncomputable def c3014 : VerifiedNonhalting4 := ⟨c3014M,
  GhostNGram.check_neverHalts c3014M c3014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3014t_closed)⟩
noncomputable def c3015M : Machine 4 := unpackMachine4 750671437
noncomputable def c3015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfd0fcbc3e33f00f100c3c30f0f0cfd
noncomputable def c3015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3015t⟩
theorem c3015t_closed : every (GhostNGram.checkLocal c3015M c3015S 1) c3015t.values = true := by
  decide +kernel
noncomputable def c3015 : VerifiedNonhalting4 := ⟨c3015M,
  GhostNGram.check_neverHalts c3015M c3015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3015t_closed)⟩
noncomputable def c3016M : Machine 4 := unpackMachine4 878671437
noncomputable def c3016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfcfdf0c83f233f00f100c3c30f0f0cfd
noncomputable def c3016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3016t⟩
theorem c3016t_closed : every (GhostNGram.checkLocal c3016M c3016S 1) c3016t.values = true := by
  decide +kernel
noncomputable def c3016 : VerifiedNonhalting4 := ⟨c3016M,
  GhostNGram.check_neverHalts c3016M c3016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3016t_closed)⟩
noncomputable def c3017M : Machine 4 := unpackMachine4 942671437
noncomputable def c3017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfd0fcbc3e33f00f100c3c30f0f0cfd
noncomputable def c3017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3017t⟩
theorem c3017t_closed : every (GhostNGram.checkLocal c3017M c3017S 1) c3017t.values = true := by
  decide +kernel
noncomputable def c3017 : VerifiedNonhalting4 := ⟨c3017M,
  GhostNGram.check_neverHalts c3017M c3017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3017t_closed)⟩
noncomputable def c3018M : Machine 4 := unpackMachine4 1070671437
noncomputable def c3018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cccfdf3f43f233f3cfc00c3c30f0f00f1
noncomputable def c3018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3018t⟩
theorem c3018t_closed : every (GhostNGram.checkLocal c3018M c3018S 1) c3018t.values = true := by
  decide +kernel
noncomputable def c3018 : VerifiedNonhalting4 := ⟨c3018M,
  GhostNGram.check_neverHalts c3018M c3018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3018t_closed)⟩
noncomputable def c3019M : Machine 4 := unpackMachine4 1134671437
noncomputable def c3019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cfcfd0fcbc3e33f00f100c3c30f0f0cfd
noncomputable def c3019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3019t⟩
theorem c3019t_closed : every (GhostNGram.checkLocal c3019M c3019S 1) c3019t.values = true := by
  decide +kernel
noncomputable def c3019 : VerifiedNonhalting4 := ⟨c3019M,
  GhostNGram.check_neverHalts c3019M c3019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3019t_closed)⟩
noncomputable def c3020M : Machine 4 := unpackMachine4 7742671437
noncomputable def c3020tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c3020tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4ffcfff0cfc0cf0f3cfcf3cfc
noncomputable def c3020tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c3020tll c3020tlr
noncomputable def c3020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf3ffbffef33ccfef0fbf3efff7cfd0ff4ffd0fcbcfe
noncomputable def c3020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3020tl c3020tr
noncomputable def c3020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3020t⟩
theorem c3020tll_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020tll.values = true := by
  decide +kernel
theorem c3020tlr_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020tlr.values = true := by
  decide +kernel
theorem c3020tl_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c3020tll c3020tlr (by decide +kernel) c3020tll_closed c3020tlr_closed
theorem c3020tr_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020tr.values = true := by
  decide +kernel
theorem c3020t_closed : every (GhostNGram.checkLocal c3020M c3020S 1) c3020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3020tl c3020tr (by decide +kernel) c3020tl_closed c3020tr_closed
noncomputable def c3020 : VerifiedNonhalting4 := ⟨c3020M,
  GhostNGram.check_neverHalts c3020M c3020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3020t_closed)⟩
noncomputable def c3021M : Machine 4 := unpackMachine4 9022671437
noncomputable def c3021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc3e333fcf2f3f4cf20fcbf3d0cf4f3d33f0030f0c3c3c03c4cfd
noncomputable def c3021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3021t⟩
theorem c3021t_closed : every (GhostNGram.checkLocal c3021M c3021S 1) c3021t.values = true := by
  decide +kernel
noncomputable def c3021 : VerifiedNonhalting4 := ⟨c3021M,
  GhostNGram.check_neverHalts c3021M c3021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3021t_closed)⟩
noncomputable def c3022M : Machine 4 := unpackMachine4 10302671437
noncomputable def c3022tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc033f0fcfc03ff0fc3c03cf0000c3f0300c3c3fcf0
noncomputable def c3022tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd3c3f403fd3cff43cfc3ccf0ff3c0c3f000f1
noncomputable def c3022tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61500) c3022tll c3022tlr
noncomputable def c3022trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3f830fefc3f83cfefc0f8333e00cc80f3200fc83f3e
noncomputable def c3022trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffcf00f3cf3cf03f3cf0cffcff83ffeffff80ccf
noncomputable def c3022tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c3022trl c3022trr
noncomputable def c3022t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c3022tl c3022tr
noncomputable def c3022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c3022t⟩
theorem c3022tll_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tll.values = true := by
  decide +kernel
theorem c3022tlr_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tlr.values = true := by
  decide +kernel
theorem c3022tl_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61500) c3022tll c3022tlr (by decide +kernel) c3022tll_closed c3022tlr_closed
theorem c3022trl_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022trl.values = true := by
  decide +kernel
theorem c3022trr_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022trr.values = true := by
  decide +kernel
theorem c3022tr_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c3022trl c3022trr (by decide +kernel) c3022trl_closed c3022trr_closed
theorem c3022t_closed : every (GhostNGram.checkLocal c3022M c3022S 2) c3022t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c3022tl c3022tr (by decide +kernel) c3022tl_closed c3022tr_closed
noncomputable def c3022 : VerifiedNonhalting4 := ⟨c3022M,
  GhostNGram.check_neverHalts c3022M c3022S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3022t_closed)⟩
noncomputable def c3023M : Machine 4 := unpackMachine4 20542671437
noncomputable def c3023t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0f8cfff3f40f133f43f23ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c3023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3023t⟩
theorem c3023t_closed : every (GhostNGram.checkLocal c3023M c3023S 1) c3023t.values = true := by
  decide +kernel
noncomputable def c3023 : VerifiedNonhalting4 := ⟨c3023M,
  GhostNGram.check_neverHalts c3023M c3023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3023t_closed)⟩
noncomputable def c3024M : Machine 4 := unpackMachine4 21822671437
noncomputable def c3024tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fd03c43f133f7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c3024tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0fffcfe3ffbc3efff43f233fbffe
noncomputable def c3024t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c3024tl c3024tr
noncomputable def c3024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3024t⟩
theorem c3024tl_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024tl.values = true := by
  decide +kernel
theorem c3024tr_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024tr.values = true := by
  decide +kernel
theorem c3024t_closed : every (GhostNGram.checkLocal c3024M c3024S 1) c3024t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c3024tl c3024tr (by decide +kernel) c3024tl_closed c3024tr_closed
noncomputable def c3024 : VerifiedNonhalting4 := ⟨c3024M,
  GhostNGram.check_neverHalts c3024M c3024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3024t_closed)⟩
noncomputable def c3025M : Machine 4 := unpackMachine4 23102671437
noncomputable def c3025tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x379dd5f1cbc01f605d72f007dc5f1cbcde7717c72f007dd5f1cbc01e60001230003800399400000000600f348000180cef2000060379d8000cac
noncomputable def c3025tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e6000da94003be2fddc000ebabf7700000003281cef2babf710fbc800bdd43ef2f8bf7133bcbe2fdc43ef2babf7133bc800bdd4
noncomputable def c3025tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3821851335868) c3025tll c3025tlr
noncomputable def c3025trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3d5f17ee3ef357c5fb8003c5f17ee3ef317c5fbb3bcc5f17ee3cda000163b3b6800058e00000194e0800045f7382000157dce0800381757ce
noncomputable def c3025trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xde76babe39c07dbe2f8e7de76f8be39c07daeaf8e70000babee7c079800bab73ef205d5fbb3bc81757ee0000f8bee7f79d800bab7
noncomputable def c3025tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3555383515118) c3025trl c3025trr
noncomputable def c3025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3821849818853) c3025tl c3025tr
noncomputable def c3025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x2eb57c62f8aeaf7c5e002c0018000), (unpackWindows 7 3 5 0x1bcec07de7793ef203cc0038000), c3025t⟩
theorem c3025tll_closed : every (GhostNGram.checkLocal c3025M c3025S 2) c3025tll.values = true := by
  decide +kernel
theorem c3025tlr_closed : every (GhostNGram.checkLocal c3025M c3025S 2) c3025tlr.values = true := by
  decide +kernel
theorem c3025tl_closed : every (GhostNGram.checkLocal c3025M c3025S 2) c3025tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3821851335868) c3025tll c3025tlr (by decide +kernel) c3025tll_closed c3025tlr_closed
theorem c3025trl_closed : every (GhostNGram.checkLocal c3025M c3025S 2) c3025trl.values = true := by
  decide +kernel
theorem c3025trr_closed : every (GhostNGram.checkLocal c3025M c3025S 2) c3025trr.values = true := by
  decide +kernel
theorem c3025tr_closed : every (GhostNGram.checkLocal c3025M c3025S 2) c3025tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3555383515118) c3025trl c3025trr (by decide +kernel) c3025trl_closed c3025trr_closed
theorem c3025t_closed : every (GhostNGram.checkLocal c3025M c3025S 2) c3025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3821849818853) c3025tl c3025tr (by decide +kernel) c3025tl_closed c3025tr_closed
noncomputable def c3025 : VerifiedNonhalting4 := ⟨c3025M,
  GhostNGram.check_neverHalts c3025M c3025S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3025t_closed)⟩
noncomputable def c3026M : Machine 4 := unpackMachine4 1288279437
noncomputable def c3026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c4cf1f3c4cfcf3f3c3000c3030f0f00f1
noncomputable def c3026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03f3ce3f3bfce3fcbff2f3f43f2cfc83ce
noncomputable def c3026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3026tl c3026tr
noncomputable def c3026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3026t⟩
theorem c3026tl_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026tl.values = true := by
  decide +kernel
theorem c3026tr_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026tr.values = true := by
  decide +kernel
theorem c3026t_closed : every (GhostNGram.checkLocal c3026M c3026S 1) c3026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3026tl c3026tr (by decide +kernel) c3026tl_closed c3026tr_closed
noncomputable def c3026 : VerifiedNonhalting4 := ⟨c3026M,
  GhostNGram.check_neverHalts c3026M c3026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3026t_closed)⟩
noncomputable def c3027M : Machine 4 := unpackMachine4 1320279437
noncomputable def c3027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f3ffbffe0fc8cfdf3f43fe33c4cfc03c7c3000c3030f0f3cf1
noncomputable def c3027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3027t⟩
theorem c3027t_closed : every (GhostNGram.checkLocal c3027M c3027S 1) c3027t.values = true := by
  decide +kernel
noncomputable def c3027 : VerifiedNonhalting4 := ⟨c3027M,
  GhostNGram.check_neverHalts c3027M c3027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3027t_closed)⟩
noncomputable def c3028M : Machine 4 := unpackMachine4 1342679437
noncomputable def c3028tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3f7f0f13c3f700f1f0ff000f13c3c703fccc3f003fc3c0f00030f00c3f0300c3f0c3fc
noncomputable def c3028tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff3f3fcf3ff3fcfcfc3f3ccfcf0ff3ff00f3cffbf3fe0cffb03f230fcbc3f2ccff80fcf
noncomputable def c3028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c3028tl c3028tr
noncomputable def c3028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3028t⟩
theorem c3028tl_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tl.values = true := by
  decide +kernel
theorem c3028tr_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028tr.values = true := by
  decide +kernel
theorem c3028t_closed : every (GhostNGram.checkLocal c3028M c3028S 2) c3028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c3028tl c3028tr (by decide +kernel) c3028tl_closed c3028tr_closed
noncomputable def c3028 : VerifiedNonhalting4 := ⟨c3028M,
  GhostNGram.check_neverHalts c3028M c3028S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3028t_closed)⟩
noncomputable def c3029M : Machine 4 := unpackMachine4 2561879437
noncomputable def c3029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcbc0ff3f4cf2f3cb03103c7c3c00c3c3033f0cfd
noncomputable def c3029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3029t⟩
theorem c3029t_closed : every (GhostNGram.checkLocal c3029M c3029S 1) c3029t.values = true := by
  decide +kernel
noncomputable def c3029 : VerifiedNonhalting4 := ⟨c3029M,
  GhostNGram.check_neverHalts c3029M c3029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3029t_closed)⟩
noncomputable def c3030M : Machine 4 := unpackMachine4 3841879437
noncomputable def c3030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3f00f1c3c7c3c00c0c30f0c0cfc
noncomputable def c3030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f3fcbff2303c3f233f7cfdc0cb3f2
noncomputable def c3030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3030tl c3030tr
noncomputable def c3030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3030t⟩
theorem c3030tl_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030tl.values = true := by
  decide +kernel
theorem c3030tr_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030tr.values = true := by
  decide +kernel
theorem c3030t_closed : every (GhostNGram.checkLocal c3030M c3030S 1) c3030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3030tl c3030tr (by decide +kernel) c3030tl_closed c3030tr_closed
noncomputable def c3030 : VerifiedNonhalting4 := ⟨c3030M,
  GhostNGram.check_neverHalts c3030M c3030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3030t_closed)⟩
noncomputable def c3031M : Machine 4 := unpackMachine4 5185879437
noncomputable def c3031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fffcb003cfcbcfd0fc8ff2c3c7cfc03c7c3c00c3c3033f0cfd
noncomputable def c3031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3031t⟩
theorem c3031t_closed : every (GhostNGram.checkLocal c3031M c3031S 1) c3031t.values = true := by
  decide +kernel
noncomputable def c3031 : VerifiedNonhalting4 := ⟨c3031M,
  GhostNGram.check_neverHalts c3031M c3031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3031t_closed)⟩
noncomputable def c3032M : Machine 4 := unpackMachine4 5313879437
noncomputable def c3032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fdf0f0cfc00c0c30f0c3cfc
noncomputable def c3032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fffcb003303f3f2f3f40320fc8ff2
noncomputable def c3032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3032tl c3032tr
noncomputable def c3032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3032t⟩
theorem c3032tl_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tl.values = true := by
  decide +kernel
theorem c3032tr_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032tr.values = true := by
  decide +kernel
theorem c3032t_closed : every (GhostNGram.checkLocal c3032M c3032S 1) c3032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3032tl c3032tr (by decide +kernel) c3032tl_closed c3032tr_closed
noncomputable def c3032 : VerifiedNonhalting4 := ⟨c3032M,
  GhostNGram.check_neverHalts c3032M c3032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3032t_closed)⟩
noncomputable def c3033M : Machine 4 := unpackMachine4 5505879437
noncomputable def c3033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c3f233f7cfdc00ccfc03c7c3000c0c30f0f00fd
noncomputable def c3033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3033t⟩
theorem c3033t_closed : every (GhostNGram.checkLocal c3033M c3033S 1) c3033t.values = true := by
  decide +kernel
noncomputable def c3033 : VerifiedNonhalting4 := ⟨c3033M,
  GhostNGram.check_neverHalts c3033M c3033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3033t_closed)⟩
noncomputable def c3034M : Machine 4 := unpackMachine4 5953879437
noncomputable def c3034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fff2c0cf3f230c83f23fc8cfd03c70f133f0030f0c3c3cf3f3cfd
noncomputable def c3034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3034t⟩
theorem c3034t_closed : every (GhostNGram.checkLocal c3034M c3034S 1) c3034t.values = true := by
  decide +kernel
noncomputable def c3034 : VerifiedNonhalting4 := ⟨c3034M,
  GhostNGram.check_neverHalts c3034M c3034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3034t_closed)⟩
noncomputable def c3035M : Machine 4 := unpackMachine4 9153879437
noncomputable def c3035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dc3c403dc0f4cfcf3f3c3000c0c30f0f00f1
noncomputable def c3035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0fffc8c03f00c3f2cfcbcfdc3f4cfdc0c8ff2
noncomputable def c3035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3035tl c3035tr
noncomputable def c3035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3035t⟩
theorem c3035tl_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035tl.values = true := by
  decide +kernel
theorem c3035tr_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035tr.values = true := by
  decide +kernel
theorem c3035t_closed : every (GhostNGram.checkLocal c3035M c3035S 1) c3035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3035tl c3035tr (by decide +kernel) c3035tl_closed c3035tr_closed
noncomputable def c3035 : VerifiedNonhalting4 := ⟨c3035M,
  GhostNGram.check_neverHalts c3035M c3035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3035t_closed)⟩
noncomputable def c3036M : Machine 4 := unpackMachine4 9217879437
noncomputable def c3036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c70f130f4cfc00c3c30f0f3cfc
noncomputable def c3036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000f003f00cff2f3f43f2cfcbff2
noncomputable def c3036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3036tl c3036tr
noncomputable def c3036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3036t⟩
theorem c3036tl_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036tl.values = true := by
  decide +kernel
theorem c3036tr_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036tr.values = true := by
  decide +kernel
theorem c3036t_closed : every (GhostNGram.checkLocal c3036M c3036S 1) c3036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3036tl c3036tr (by decide +kernel) c3036tl_closed c3036tr_closed
noncomputable def c3036 : VerifiedNonhalting4 := ⟨c3036M,
  GhostNGram.check_neverHalts c3036M c3036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3036t_closed)⟩
noncomputable def c3037M : Machine 4 := unpackMachine4 9537879437
noncomputable def c3037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d00c40f100f7c3c00c3c3030f0cfc
noncomputable def c3037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff00c00f303c3f233f7cfd03c8c03
noncomputable def c3037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3037tl c3037tr
noncomputable def c3037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3037t⟩
theorem c3037tl_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037tl.values = true := by
  decide +kernel
theorem c3037tr_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037tr.values = true := by
  decide +kernel
theorem c3037t_closed : every (GhostNGram.checkLocal c3037M c3037S 1) c3037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3037tl c3037tr (by decide +kernel) c3037tl_closed c3037tr_closed
noncomputable def c3037 : VerifiedNonhalting4 := ⟨c3037M,
  GhostNGram.check_neverHalts c3037M c3037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3037t_closed)⟩
noncomputable def c3038M : Machine 4 := unpackMachine4 9793879437
noncomputable def c3038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f03fc3233f7cfd0fc80f130f7c3c00c3c3033f3c3d
noncomputable def c3038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3038t⟩
theorem c3038t_closed : every (GhostNGram.checkLocal c3038M c3038S 1) c3038t.values = true := by
  decide +kernel
noncomputable def c3038 : VerifiedNonhalting4 := ⟨c3038M,
  GhostNGram.check_neverHalts c3038M c3038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3038t_closed)⟩
noncomputable def c3039M : Machine 4 := unpackMachine4 10177879437
noncomputable def c3039tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c3039tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf4331f3f0ffcfff00f1
noncomputable def c3039tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c3039tll c3039tlr
noncomputable def c3039trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30fcbc33fccfffd33f7cfd3ff40f2
noncomputable def c3039trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3ff0f3fcfff3f03cccf
noncomputable def c3039tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c3039trl c3039trr
noncomputable def c3039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c3039tl c3039tr
noncomputable def c3039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3039t⟩
theorem c3039tll_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tll.values = true := by
  decide +kernel
theorem c3039tlr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tlr.values = true := by
  decide +kernel
theorem c3039tl_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c3039tll c3039tlr (by decide +kernel) c3039tll_closed c3039tlr_closed
theorem c3039trl_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039trl.values = true := by
  decide +kernel
theorem c3039trr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039trr.values = true := by
  decide +kernel
theorem c3039tr_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c3039trl c3039trr (by decide +kernel) c3039trl_closed c3039trr_closed
theorem c3039t_closed : every (GhostNGram.checkLocal c3039M c3039S 1) c3039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c3039tl c3039tr (by decide +kernel) c3039tl_closed c3039tr_closed
noncomputable def c3039 : VerifiedNonhalting4 := ⟨c3039M,
  GhostNGram.check_neverHalts c3039M c3039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3039t_closed)⟩
noncomputable def c3040M : Machine 4 := unpackMachine4 11585879437
noncomputable def c3040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f0fc8003003c0f133f7c3c00c3c3033f3cfd
noncomputable def c3040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3040t⟩
theorem c3040t_closed : every (GhostNGram.checkLocal c3040M c3040S 1) c3040t.values = true := by
  decide +kernel
noncomputable def c3040 : VerifiedNonhalting4 := ⟨c3040M,
  GhostNGram.check_neverHalts c3040M c3040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3040t_closed)⟩
noncomputable def c3041M : Machine 4 := unpackMachine4 11905879437
noncomputable def c3041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f0fc8003003c0f133f7c3c00c3c3033f3cfd
noncomputable def c3041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3041t⟩
theorem c3041t_closed : every (GhostNGram.checkLocal c3041M c3041S 1) c3041t.values = true := by
  decide +kernel
noncomputable def c3041 : VerifiedNonhalting4 := ⟨c3041M,
  GhostNGram.check_neverHalts c3041M c3041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3041t_closed)⟩
noncomputable def c3042M : Machine 4 := unpackMachine4 11969879437
noncomputable def c3042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f0fcbcfd03c800303c4cfc00c4c3c00c3c30f0f0cfd
noncomputable def c3042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3042t⟩
theorem c3042t_closed : every (GhostNGram.checkLocal c3042M c3042S 1) c3042t.values = true := by
  decide +kernel
noncomputable def c3042 : VerifiedNonhalting4 := ⟨c3042M,
  GhostNGram.check_neverHalts c3042M c3042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3042t_closed)⟩
noncomputable def c3043M : Machine 4 := unpackMachine4 12033879437
noncomputable def c3043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f003cc0f0fcbcfd00c800303f4cfc03c7c3000c0c30f0f0cfd
noncomputable def c3043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3043t⟩
theorem c3043t_closed : every (GhostNGram.checkLocal c3043M c3043S 1) c3043t.values = true := by
  decide +kernel
noncomputable def c3043 : VerifiedNonhalting4 := ⟨c3043M,
  GhostNGram.check_neverHalts c3043M c3043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3043t_closed)⟩
noncomputable def c3044M : Machine 4 := unpackMachine4 12545879437
noncomputable def c3044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff3cfc3ff3c3c00c3c3003c0cfc
noncomputable def c3044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c3f20fc4cfdf3f4033
noncomputable def c3044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3044tl c3044tr
noncomputable def c3044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3044t⟩
theorem c3044tl_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044tl.values = true := by
  decide +kernel
theorem c3044tr_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044tr.values = true := by
  decide +kernel
theorem c3044t_closed : every (GhostNGram.checkLocal c3044M c3044S 1) c3044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3044tl c3044tr (by decide +kernel) c3044tl_closed c3044tr_closed
noncomputable def c3044 : VerifiedNonhalting4 := ⟨c3044M,
  GhostNGram.check_neverHalts c3044M c3044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3044t_closed)⟩
noncomputable def c3045M : Machine 4 := unpackMachine4 12609879437
noncomputable def c3045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f0fc8033003c0f133f7c3c00c3c3033f3cfd
noncomputable def c3045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3045t⟩
theorem c3045t_closed : every (GhostNGram.checkLocal c3045M c3045S 1) c3045t.values = true := by
  decide +kernel
noncomputable def c3045 : VerifiedNonhalting4 := ⟨c3045M,
  GhostNGram.check_neverHalts c3045M c3045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3045t_closed)⟩
noncomputable def c3046M : Machine 4 := unpackMachine4 12673879437
noncomputable def c3046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f00cc0f20fc800f33f4cfc03c4c3c00c3c30f0f3cfd
noncomputable def c3046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3046t⟩
theorem c3046t_closed : every (GhostNGram.checkLocal c3046M c3046S 1) c3046t.values = true := by
  decide +kernel
noncomputable def c3046 : VerifiedNonhalting4 := ⟨c3046M,
  GhostNGram.check_neverHalts c3046M c3046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3046t_closed)⟩
noncomputable def c3047M : Machine 4 := unpackMachine4 15365079437
noncomputable def c3047tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f103f7cfcf0c40f1c0f3c3c00c0c30f0c0cfc
noncomputable def c3047tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcccef338c3fcfc8ff233f7cfd0fcbff2
noncomputable def c3047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3047tl c3047tr
noncomputable def c3047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3047t⟩
theorem c3047tl_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047tl.values = true := by
  decide +kernel
theorem c3047tr_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047tr.values = true := by
  decide +kernel
theorem c3047t_closed : every (GhostNGram.checkLocal c3047M c3047S 1) c3047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3047tl c3047tr (by decide +kernel) c3047tl_closed c3047tr_closed
noncomputable def c3047 : VerifiedNonhalting4 := ⟨c3047M,
  GhostNGram.check_neverHalts c3047M c3047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3047t_closed)⟩
noncomputable def c3048M : Machine 4 := unpackMachine4 15371479437
noncomputable def c3048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7c3103c70f1f0f0cfc00c0c30f0c3cfc
noncomputable def c3048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ff00e333bccecfc8ff2f3f40320fcbff2
noncomputable def c3048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3048tl c3048tr
noncomputable def c3048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3048t⟩
theorem c3048tl_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048tl.values = true := by
  decide +kernel
theorem c3048tr_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048tr.values = true := by
  decide +kernel
theorem c3048t_closed : every (GhostNGram.checkLocal c3048M c3048S 1) c3048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3048tl c3048tr (by decide +kernel) c3048tl_closed c3048tr_closed
noncomputable def c3048 : VerifiedNonhalting4 := ⟨c3048M,
  GhostNGram.check_neverHalts c3048M c3048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3048t_closed)⟩
noncomputable def c3049M : Machine 4 := unpackMachine4 15374679437
noncomputable def c3049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7c3103c70f133f3cfc00c3c30f0f0c31
noncomputable def c3049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcce00ff03f033b0cecfc8ff2ffc8cce
noncomputable def c3049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3049tl c3049tr
noncomputable def c3049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3049t⟩
theorem c3049tl_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049tl.values = true := by
  decide +kernel
theorem c3049tr_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049tr.values = true := by
  decide +kernel
theorem c3049t_closed : every (GhostNGram.checkLocal c3049M c3049S 1) c3049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3049tl c3049tr (by decide +kernel) c3049tl_closed c3049tr_closed
noncomputable def c3049 : VerifiedNonhalting4 := ⟨c3049M,
  GhostNGram.check_neverHalts c3049M c3049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3049t_closed)⟩
noncomputable def c3050M : Machine 4 := unpackMachine4 15387479437
noncomputable def c3050tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x557bdef7c4155f25bdf105572def7c407880036a500012766a740006f99a9d05565e4b6e62d58000281000fbdf3320003f24ecd8000e000e25000000001803c520000600078800048c000f2df33200000003281
noncomputable def c3050tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaef7c5e7002bc93979c00acb7c5e70001bdf2558003979274600012df2558f16800058f002bbdef8b800af25be2e002b2def8b8000724eb1e0001be48e0800049d63823c5a00178b807880bc936
noncomputable def c3050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c3050tl c3050tr
noncomputable def c3050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdf25be00bcdef72def92d9792e49c00140018000), (unpackWindows 5 3 5 0x1501e278b40038000), c3050t⟩
theorem c3050tl_closed : every (GhostNGram.checkLocal c3050M c3050S 2) c3050tl.values = true := by
  decide +kernel
theorem c3050tr_closed : every (GhostNGram.checkLocal c3050M c3050S 2) c3050tr.values = true := by
  decide +kernel
theorem c3050t_closed : every (GhostNGram.checkLocal c3050M c3050S 2) c3050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c3050tl c3050tr (by decide +kernel) c3050tl_closed c3050tr_closed
noncomputable def c3050 : VerifiedNonhalting4 := ⟨c3050M,
  GhostNGram.check_neverHalts c3050M c3050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3050t_closed)⟩
noncomputable def c3051M : Machine 4 := unpackMachine4 15397079437
noncomputable def c3051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3ff3f43f233fbc3103c7c3c00c3c3033f0cfd
noncomputable def c3051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3051t⟩
theorem c3051t_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051t.values = true := by
  decide +kernel
noncomputable def c3051 : VerifiedNonhalting4 := ⟨c3051M,
  GhostNGram.check_neverHalts c3051M c3051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3051t_closed)⟩
noncomputable def c3052M : Machine 4 := unpackMachine4 15403479437
noncomputable def c3052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fbc3ff0fbc320fc8cfe33f7c3103c7c3c00c3c3033f3cfd
noncomputable def c3052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3052t⟩
theorem c3052t_closed : every (GhostNGram.checkLocal c3052M c3052S 1) c3052t.values = true := by
  decide +kernel
noncomputable def c3052 : VerifiedNonhalting4 := ⟨c3052M,
  GhostNGram.check_neverHalts c3052M c3052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3052t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
