import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part166
noncomputable def c289M : Machine 4 := unpackMachine4 216308897
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f4f03d003c7f03100cc430f1cc0c4c031f00c4f30c000c0330cfcc30f031
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0c3f030c30cec003800cecc33b3cf23f3c80cf230cf7c33d0f3cbfcf2
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 472308897
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4f31fcc40f130c7c3100c0c0c3c30331
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3303c30cccef33b003fcf40f2f0f433d3cf40ce
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 536308897
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3df0f433d3fc40f133c4c3d3c33ff03033f3000c3c30f3c0331
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c3cc0f0c33f38cce0f3b00303c8c323cc8ffd33f7cfdfff40ce
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 792308897
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f4cf1f3c40f13cc7f31c3c433130c7c313c300303033c0cfc33331
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f3c0cf33333380cec33bcce33c80f2c3c8f3d0cf733dfcf7cf2
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 1112308897
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d3cf4ff130f7c3d0cc40f100c0c0c3c30cf1
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcf033cccf0f30338ccef3f7ffd03c8fce
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 1) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 1) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 7704308997
noncomputable def c294t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0338ccefcf433d3cf40f230f40f133c4f0c00c0c0c0cc7c3d
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c294t⟩
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  decide +kernel
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 20504308997
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433d0fc4ff130f433103c4c0c00c00f03c30cf1
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce00fc0ce33383ce3ff7ffdfcf4cfdf3f40f2
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 88309097
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303d3c0f400f10c3c730f10ccf3f33c000c0c030f00f00331
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc30f30cecc00cf0c3ff3c800cef0cf40cf23f3c830ce
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 152309097
noncomputable def c297tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c703130c4f3c00c0c3cf0f3f3c
noncomputable def c297tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f4cf1f3c40f1ccc4f31fcc70f1
noncomputable def c297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c297tll c297tlr
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03fc0ccce033b0cef338cf203cb0f23cf7c3d0cf733dfcf7cf2
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c297t⟩
theorem c297tll_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tll.values = true := by
  decide +kernel
theorem c297tlr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tlr.values = true := by
  decide +kernel
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c297tll c297tlr (by decide +kernel) c297tll_closed c297tlr_closed
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 216309097
noncomputable def c298t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0c30033830ce033c8f03d00cf7c00e0c3c40331003c4f031000c0333cfc0c4303d
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c298t⟩
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 2) c298t.values = true := by
  decide +kernel
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 408309097
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4cf130f433100c0c3c3cf00f1
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0c0ce3cf7f3d03c8cce
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 472309097
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f4cf130f433100c0c3c3cf00f1
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0c0ce3cf7f3d03c8cce
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 536309097
noncomputable def c301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf403d30f7c3d0cc40f100c0c3c3cf0cf1
noncomputable def c301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3333bc03fc0cf0efcf40f230380ce
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c301t⟩
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tl.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 1) c301tr.values = true := by
  decide +kernel
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 1) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 792309097
noncomputable def c302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40f133c7cf1f0c433100c0c3c3cf3f31
noncomputable def c302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cfccef0cff3303c80ce0cf4f3dfcf4cce
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c302t⟩
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tl.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 1) c302tr.values = true := by
  decide +kernel
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 1) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 856309097
noncomputable def c303t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ce3c3cff00e00cf40cf20033830f10c0f40331000c0333c003c4f03d
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c303t⟩
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 2) c303t.values = true := by
  decide +kernel
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
noncomputable def c304M : Machine 4 := unpackMachine4 1112309097
noncomputable def c304tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3d30f7c3d0cf40f133c4f3c00c0c3c0cc4ff1
noncomputable def c304tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfff33f3bc33fccc0ce333bffdf3f4ffd03c83ce
noncomputable def c304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c304tl c304tr
noncomputable def c304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c304t⟩
theorem c304tl_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tl.values = true := by
  decide +kernel
theorem c304tr_closed : every (GhostNGram.checkLocal c304M c304S 1) c304tr.values = true := by
  decide +kernel
theorem c304t_closed : every (GhostNGram.checkLocal c304M c304S 1) c304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c304tl c304tr (by decide +kernel) c304tl_closed c304tr_closed
noncomputable def c304 : VerifiedNonhalting4 := ⟨c304M,
  GhostNGram.check_neverHalts c304M c304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c304t_closed)⟩
noncomputable def c305M : Machine 4 := unpackMachine4 1176309097
noncomputable def c305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d3cf4ff130f7c3d0cc40f100c0c3c3cf0cf1
noncomputable def c305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfc33fccfcf30338ccef3f7ffd03c8fce
noncomputable def c305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c305tl c305tr
noncomputable def c305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c305t⟩
theorem c305tl_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tl.values = true := by
  decide +kernel
theorem c305tr_closed : every (GhostNGram.checkLocal c305M c305S 1) c305tr.values = true := by
  decide +kernel
theorem c305t_closed : every (GhostNGram.checkLocal c305M c305S 1) c305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c305tl c305tr (by decide +kernel) c305tl_closed c305tr_closed
noncomputable def c305 : VerifiedNonhalting4 := ⟨c305M,
  GhostNGram.check_neverHalts c305M c305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c305t_closed)⟩
noncomputable def c306M : Machine 4 := unpackMachine4 7704309197
noncomputable def c306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33c0ce333bf3d0cf4f3d03c8c3d03c4cf13cf00300cc0c3c0cc7c3d
noncomputable def c306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c306t⟩
theorem c306t_closed : every (GhostNGram.checkLocal c306M c306S 1) c306t.values = true := by
  decide +kernel
noncomputable def c306 : VerifiedNonhalting4 := ⟨c306M,
  GhostNGram.check_neverHalts c306M c306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c306t_closed)⟩
noncomputable def c307M : Machine 4 := unpackMachine4 20504309197
noncomputable def c307tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433d0fc4ff130f433103c4c3c00c03f03cf0cf1
noncomputable def c307tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce03fc0ce33383ce3ff7ffdfcf4cfdf3f40f2
noncomputable def c307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c307tl c307tr
noncomputable def c307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c307t⟩
theorem c307tl_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tl.values = true := by
  decide +kernel
theorem c307tr_closed : every (GhostNGram.checkLocal c307M c307S 1) c307tr.values = true := by
  decide +kernel
theorem c307t_closed : every (GhostNGram.checkLocal c307M c307S 1) c307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c307tl c307tr (by decide +kernel) c307tl_closed c307tr_closed
noncomputable def c307 : VerifiedNonhalting4 := ⟨c307M,
  GhostNGram.check_neverHalts c307M c307S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c307t_closed)⟩
noncomputable def c308M : Machine 4 := unpackMachine4 1304788817
noncomputable def c308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3df0f40f133c4ff1c3c33f000c3030ccc0331
noncomputable def c308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ccce3f38c0ffff40f23cf7f3df3f40ce
noncomputable def c308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c308tl c308tr
noncomputable def c308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c308t⟩
theorem c308tl_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tl.values = true := by
  decide +kernel
theorem c308tr_closed : every (GhostNGram.checkLocal c308M c308S 1) c308tr.values = true := by
  decide +kernel
theorem c308t_closed : every (GhostNGram.checkLocal c308M c308S 1) c308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c308tl c308tr (by decide +kernel) c308tl_closed c308tr_closed
noncomputable def c308 : VerifiedNonhalting4 := ⟨c308M,
  GhostNGram.check_neverHalts c308M c308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c308t_closed)⟩
noncomputable def c309M : Machine 4 := unpackMachine4 3928788817
noncomputable def c309tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032303c8c33d3c0f4033df0cf430f1cc3c40331000c0c030003c4303d
noncomputable def c309tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3f300fcc33b30030cc3ffcf20033b3cf2033c83cf23f3c830ce
noncomputable def c309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c309tl c309tr
noncomputable def c309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c309t⟩
theorem c309tl_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tl.values = true := by
  decide +kernel
theorem c309tr_closed : every (GhostNGram.checkLocal c309M c309S 2) c309tr.values = true := by
  decide +kernel
theorem c309t_closed : every (GhostNGram.checkLocal c309M c309S 2) c309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c309tl c309tr (by decide +kernel) c309tl_closed c309tr_closed
noncomputable def c309 : VerifiedNonhalting4 := ⟨c309M,
  GhostNGram.check_neverHalts c309M c309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c309t_closed)⟩
noncomputable def c310M : Machine 4 := unpackMachine4 4568788817
noncomputable def c310tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc4f331cf0c403310ccc4f031fc0c43031000c0f030cc0c43c31
noncomputable def c310tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf13f3c430f13c3c7f0f13fcc7ff3103cc43f31cfcc400f1
noncomputable def c310tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c310tlll c310tllr
noncomputable def c310tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333dcccf4033d30cf7c33d0c0f4f03d0cfc4f3f1fcfc7f03d
noncomputable def c310tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fd3c3f4ff3dffcf430fdf3cf43f3dfccf40f3d33cf73f3d
noncomputable def c310tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c310tlrl c310tlrr
noncomputable def c310tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c310tll c310tlr
noncomputable def c310trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3cbfcf2f33c83cf2cf3cbc0f2033c8c0323f3f7fcfd303c8ccf2
noncomputable def c310trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcce3333b30ce3c33bf0ce33c3800cef0fc8c00e30c3830ce
noncomputable def c310trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c310trll c310trlr
noncomputable def c310trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cefcf3bc3ce0cf3b33ceff33803ce0f33b3cce3f338c3ce
noncomputable def c310trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330cfcf33f3f0f3fc3fff0f3cc3ff30fcc03c330fccc3c3f0f
noncomputable def c310trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c310trrl c310trrr
noncomputable def c310tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249038) c310trl c310trr
noncomputable def c310t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c310tl c310tr
noncomputable def c310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c310t⟩
theorem c310tlll_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tlll.values = true := by
  decide +kernel
theorem c310tllr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tllr.values = true := by
  decide +kernel
theorem c310tll_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c310tlll c310tllr (by decide +kernel) c310tlll_closed c310tllr_closed
theorem c310tlrl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tlrl.values = true := by
  decide +kernel
theorem c310tlrr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tlrr.values = true := by
  decide +kernel
theorem c310tlr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c310tlrl c310tlrr (by decide +kernel) c310tlrl_closed c310tlrr_closed
theorem c310tl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c310tll c310tlr (by decide +kernel) c310tll_closed c310tlr_closed
theorem c310trll_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trll.values = true := by
  decide +kernel
theorem c310trlr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trlr.values = true := by
  decide +kernel
theorem c310trl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c310trll c310trlr (by decide +kernel) c310trll_closed c310trlr_closed
theorem c310trrl_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trrl.values = true := by
  decide +kernel
theorem c310trrr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trrr.values = true := by
  decide +kernel
theorem c310trr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c310trrl c310trrr (by decide +kernel) c310trrl_closed c310trrr_closed
theorem c310tr_closed : every (GhostNGram.checkLocal c310M c310S 2) c310tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249038) c310trl c310trr (by decide +kernel) c310trl_closed c310trr_closed
theorem c310t_closed : every (GhostNGram.checkLocal c310M c310S 2) c310t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c310tl c310tr (by decide +kernel) c310tl_closed c310tr_closed
noncomputable def c310 : VerifiedNonhalting4 := ⟨c310M,
  GhostNGram.check_neverHalts c310M c310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c310t_closed)⟩
noncomputable def c311M : Machine 4 := unpackMachine4 11928788817
noncomputable def c311t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c00f303ccce03c80ce000cf3df0f433d33c40300cc40f130f7f3d
noncomputable def c311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c311t⟩
theorem c311t_closed : every (GhostNGram.checkLocal c311M c311S 1) c311t.values = true := by
  decide +kernel
noncomputable def c311 : VerifiedNonhalting4 := ⟨c311M,
  GhostNGram.check_neverHalts c311M c311S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c311t_closed)⟩
noncomputable def c312M : Machine 4 := unpackMachine4 12568788817
noncomputable def c312tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3d30f7c3d0cf4cf10fc433100c00f003c4ff1
noncomputable def c312tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f3f38033003c0ce333bffdf3f4ffd03c83ce
noncomputable def c312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c312tl c312tr
noncomputable def c312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c312t⟩
theorem c312tl_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tl.values = true := by
  decide +kernel
theorem c312tr_closed : every (GhostNGram.checkLocal c312M c312S 1) c312tr.values = true := by
  decide +kernel
theorem c312t_closed : every (GhostNGram.checkLocal c312M c312S 1) c312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c312tl c312tr (by decide +kernel) c312tl_closed c312tr_closed
noncomputable def c312 : VerifiedNonhalting4 := ⟨c312M,
  GhostNGram.check_neverHalts c312M c312S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c312t_closed)⟩
noncomputable def c313M : Machine 4 := unpackMachine4 14104788817
noncomputable def c313tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433d33c4ff130f7ff00cc7f3000c3c30f3c00f1
noncomputable def c313tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f33383ce3f3bffd03cbcfdfcf4cfd3ff40ce
noncomputable def c313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c313tl c313tr
noncomputable def c313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c313t⟩
theorem c313tl_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tl.values = true := by
  decide +kernel
theorem c313tr_closed : every (GhostNGram.checkLocal c313M c313S 1) c313tr.values = true := by
  decide +kernel
theorem c313t_closed : every (GhostNGram.checkLocal c313M c313S 1) c313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c313tl c313tr (by decide +kernel) c313tl_closed c313tr_closed
noncomputable def c313 : VerifiedNonhalting4 := ⟨c313M,
  GhostNGram.check_neverHalts c313M c313S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c313t_closed)⟩
noncomputable def c314M : Machine 4 := unpackMachine4 16728788817
noncomputable def c314tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc0c8f33dfccf4033d3c0f7f03d0ccf43cf13c3c7f0f1003c40030f00c003310c3c4303d
noncomputable def c314tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfccfff03f0ccfffcce0f338fccefc00ff0ce0c338f0ceff3cbf0f2033c8fcf2003380cce
noncomputable def c314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c314tl c314tr
noncomputable def c314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c314t⟩
theorem c314tl_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tl.values = true := by
  decide +kernel
theorem c314tr_closed : every (GhostNGram.checkLocal c314M c314S 2) c314tr.values = true := by
  decide +kernel
theorem c314t_closed : every (GhostNGram.checkLocal c314M c314S 2) c314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c314tl c314tr (by decide +kernel) c314tl_closed c314tr_closed
noncomputable def c314 : VerifiedNonhalting4 := ⟨c314M,
  GhostNGram.check_neverHalts c314M c314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c314t_closed)⟩
noncomputable def c315M : Machine 4 := unpackMachine4 17368788817
noncomputable def c315tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9c1e540005bf6281000a0001634000000328100000000602a748000180aed200006000000170281
noncomputable def c315tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xe3edbf54f5d800cfd5dd760033f5405c80009addd4e000fa94f5d8003ea5dd76000fa94002800bcc1
noncomputable def c315tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94832533) c315tlll c315tllr
noncomputable def c315tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2e0580004e0f382aeea000183805cdbf69fd01723eda7f405cb3f69fdaeea0000e08002f6dfcd93d776fdbf5775ddbf6fd5dd76cfdbf5775d8fb6fd5000ecfdbf54f5db3f6fd5000f6fdbf54002fedfcd9
noncomputable def c315tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055907344341) c315tll c315tlr
noncomputable def c315trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaeea067f76807afed3dc2aeea01f776807a8013dc20001db7ec780007edfb1eaeea00036c807af6d3dc2
noncomputable def c315trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaeea067edbabba807db6e01ea067edb8002fed3866aeebfb7f7680028013866000bdb4e19807a807db6e
noncomputable def c315trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3005125361114) c315trll c315trlr
noncomputable def c315trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xdd776fdabff75d8fb6affdd76cfdabff75d8003af73d76cfdab3cf5ddbf6acfdd760032bfcf5d8000acf000e09c2afc003da70abfdd4e000120ebbaf6dfb6e01ebfb7edbabbafedfb6edd76000120cf5d8fb6acf
noncomputable def c315tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33007991662) c315trl c315trr
noncomputable def c315t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3005001227038) c315tl c315tr
noncomputable def c315S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xfdbfdb7c0cf807db7eccfd87db7ed3eda6004ed3802700018002c0018000), (unpackWindows 8 3 5 0xdd767aeebba80f5dd4e001c0028000), c315t⟩
theorem c315tlll_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tlll.values = true := by
  decide +kernel
theorem c315tllr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tllr.values = true := by
  decide +kernel
theorem c315tll_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94832533) c315tlll c315tllr (by decide +kernel) c315tlll_closed c315tllr_closed
theorem c315tlr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tlr.values = true := by
  decide +kernel
theorem c315tl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055907344341) c315tll c315tlr (by decide +kernel) c315tll_closed c315tlr_closed
theorem c315trll_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trll.values = true := by
  decide +kernel
theorem c315trlr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trlr.values = true := by
  decide +kernel
theorem c315trl_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3005125361114) c315trll c315trlr (by decide +kernel) c315trll_closed c315trlr_closed
theorem c315trr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315trr.values = true := by
  decide +kernel
theorem c315tr_closed : every (GhostNGram.checkLocal c315M c315S 2) c315tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33007991662) c315trl c315trr (by decide +kernel) c315trl_closed c315trr_closed
theorem c315t_closed : every (GhostNGram.checkLocal c315M c315S 2) c315t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3005001227038) c315tl c315tr (by decide +kernel) c315tl_closed c315tr_closed
noncomputable def c315 : VerifiedNonhalting4 := ⟨c315M,
  GhostNGram.check_neverHalts c315M c315S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c315t_closed)⟩
noncomputable def c316M : Machine 4 := unpackMachine4 24728788817
noncomputable def c316tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433d03c4cf100c03300cc4ff1
noncomputable def c316tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3c330fcf3f0338ccef3f7ffd03c8fce
noncomputable def c316t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c316tl c316tr
noncomputable def c316S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c316t⟩
theorem c316tl_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tl.values = true := by
  decide +kernel
theorem c316tr_closed : every (GhostNGram.checkLocal c316M c316S 1) c316tr.values = true := by
  decide +kernel
theorem c316t_closed : every (GhostNGram.checkLocal c316M c316S 1) c316t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c316tl c316tr (by decide +kernel) c316tl_closed c316tr_closed
noncomputable def c316 : VerifiedNonhalting4 := ⟨c316M,
  GhostNGram.check_neverHalts c316M c316S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c316t_closed)⟩
noncomputable def c317M : Machine 4 := unpackMachine4 25368788817
noncomputable def c317tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3d30f7c3d0cf4cf10fc433100c03f003c4ff1
noncomputable def c317tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfc0ff3f383f330fc0ce333bffdf3f4ffd03c83ce
noncomputable def c317t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c317tl c317tr
noncomputable def c317S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c317t⟩
theorem c317tl_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tl.values = true := by
  decide +kernel
theorem c317tr_closed : every (GhostNGram.checkLocal c317M c317S 1) c317tr.values = true := by
  decide +kernel
theorem c317t_closed : every (GhostNGram.checkLocal c317M c317S 1) c317t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c317tl c317tr (by decide +kernel) c317tl_closed c317tr_closed
noncomputable def c317 : VerifiedNonhalting4 := ⟨c317M,
  GhostNGram.check_neverHalts c317M c317S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c317t_closed)⟩
noncomputable def c318M : Machine 4 := unpackMachine4 25108817
noncomputable def c318tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4ff130f7c3d03c4cf100c03f00cc43f1
noncomputable def c318tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f380ce33383ce3ff7ffdfcf4cfdf3f40f2
noncomputable def c318t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c318tl c318tr
noncomputable def c318S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c318t⟩
theorem c318tl_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tl.values = true := by
  decide +kernel
theorem c318tr_closed : every (GhostNGram.checkLocal c318M c318S 1) c318tr.values = true := by
  decide +kernel
theorem c318t_closed : every (GhostNGram.checkLocal c318M c318S 1) c318t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c318tl c318tr (by decide +kernel) c318tl_closed c318tr_closed
noncomputable def c318 : VerifiedNonhalting4 := ⟨c318M,
  GhostNGram.check_neverHalts c318M c318S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c318t_closed)⟩
noncomputable def c319M : Machine 4 := unpackMachine4 89588837
noncomputable def c319tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc4c3d33c433103c43f1033000c0c300f000c03300fc03cc
noncomputable def c319tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce0f0ccce03c80ce0f3bcfd3ff7f3d0cf4f3d33f7ffd
noncomputable def c319t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c319tl c319tr
noncomputable def c319S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c319t⟩
theorem c319tl_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tl.values = true := by
  decide +kernel
theorem c319tr_closed : every (GhostNGram.checkLocal c319M c319S 1) c319tr.values = true := by
  decide +kernel
theorem c319t_closed : every (GhostNGram.checkLocal c319M c319S 1) c319t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c319tl c319tr (by decide +kernel) c319tl_closed c319tr_closed
noncomputable def c319 : VerifiedNonhalting4 := ⟨c319M,
  GhostNGram.check_neverHalts c319M c319S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c319t_closed)⟩
noncomputable def c320M : Machine 4 := unpackMachine4 89588857
noncomputable def c320t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30338ccefcf433d3cf40f230f4cf100f433100c00cc03c7c3d
noncomputable def c320S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c320t⟩
theorem c320t_closed : every (GhostNGram.checkLocal c320M c320S 1) c320t.values = true := by
  decide +kernel
noncomputable def c320 : VerifiedNonhalting4 := ⟨c320M,
  GhostNGram.check_neverHalts c320M c320S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c320t_closed)⟩
noncomputable def c321M : Machine 4 := unpackMachine4 89588877
noncomputable def c321tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4f31fcc40f130c7c3100c00cc00c4331
noncomputable def c321tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce0f0c30e0338ccefcf40f2f0f433d3cf400e
noncomputable def c321t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c321tl c321tr
noncomputable def c321S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c321t⟩
theorem c321tl_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tl.values = true := by
  decide +kernel
theorem c321tr_closed : every (GhostNGram.checkLocal c321M c321S 1) c321tr.values = true := by
  decide +kernel
theorem c321t_closed : every (GhostNGram.checkLocal c321M c321S 1) c321t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c321tl c321tr (by decide +kernel) c321tl_closed c321tr_closed
noncomputable def c321 : VerifiedNonhalting4 := ⟨c321M,
  GhostNGram.check_neverHalts c321M c321S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c321t_closed)⟩
noncomputable def c322M : Machine 4 := unpackMachine4 89588937
noncomputable def c322t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30338ccefcf433d3cf40f230f40f133c40cc00c03300cc7c3d
noncomputable def c322S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c322t⟩
theorem c322t_closed : every (GhostNGram.checkLocal c322M c322S 1) c322t.values = true := by
  decide +kernel
noncomputable def c322 : VerifiedNonhalting4 := ⟨c322M,
  GhostNGram.check_neverHalts c322M c322S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c322t_closed)⟩
noncomputable def c323M : Machine 4 := unpackMachine4 89588957
noncomputable def c323t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33383c303c8f3dfcf40cef0f4cf130f433100c00cc03c433d
noncomputable def c323S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c323t⟩
theorem c323t_closed : every (GhostNGram.checkLocal c323M c323S 1) c323t.values = true := by
  decide +kernel
noncomputable def c323 : VerifiedNonhalting4 := ⟨c323M,
  GhostNGram.check_neverHalts c323M c323S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c323t_closed)⟩
noncomputable def c324M : Machine 4 := unpackMachine4 89588977
noncomputable def c324tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d03c4cf130f40cc00c000c0c30331
noncomputable def c324tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30338cce030c3323cf7f3d00c80f2
noncomputable def c324t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c324tl c324tr
noncomputable def c324S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c324t⟩
theorem c324tl_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tl.values = true := by
  decide +kernel
theorem c324tr_closed : every (GhostNGram.checkLocal c324M c324S 1) c324tr.values = true := by
  decide +kernel
theorem c324t_closed : every (GhostNGram.checkLocal c324M c324S 1) c324t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c324tl c324tr (by decide +kernel) c324tl_closed c324tr_closed
noncomputable def c324 : VerifiedNonhalting4 := ⟨c324M,
  GhostNGram.check_neverHalts c324M c324S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c324t_closed)⟩
noncomputable def c325M : Machine 4 := unpackMachine4 89588997
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d0cf4ff133c43f130f43cc0cc43f000c00f003300f1
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c3c333383ce3f3bffd03cbcfdfcf4cfd3ff40ce
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 89589037
noncomputable def c326tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c326tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c433103c4ffc33f3cfc0ff3ffc
noncomputable def c326tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c326tll c326tlr
noncomputable def c326trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfdf3f4f3d30f7c3d0cf7f3d
noncomputable def c326trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfceff3bcce03c80ce33383ce
noncomputable def c326tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c326trl c326trr
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c326t⟩
theorem c326tll_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tll.values = true := by
  decide +kernel
theorem c326tlr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tlr.values = true := by
  decide +kernel
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c326tll c326tlr (by decide +kernel) c326tll_closed c326tlr_closed
theorem c326trl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326trl.values = true := by
  decide +kernel
theorem c326trr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326trr.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c326trl c326trr (by decide +kernel) c326trl_closed c326trr_closed
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 89589057
noncomputable def c327t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33383c303c8f3dfcf40cef0f4cf130f433100c00fc03c433d
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  decide +kernel
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 89589077
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f403d30f40f100c00fc0cc4cf1
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c0ce3338c0e3cf7f3d03c8f0e
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 1) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 1) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 89589137
noncomputable def c329tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f433d0fc4ff130f433103c40fc00c03f00ff0cf1
noncomputable def c329tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0f0c0ce33383ce3ff7ffdfcf4cfdf3f40f2
noncomputable def c329t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c329tl c329tr
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c329t⟩
theorem c329tl_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tl.values = true := by
  decide +kernel
theorem c329tr_closed : every (GhostNGram.checkLocal c329M c329S 1) c329tr.values = true := by
  decide +kernel
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c329tl c329tr (by decide +kernel) c329tl_closed c329tr_closed
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 89589157
noncomputable def c330tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d0cf43f13fc4c3d0cc40f100c00fc0ff0cf1
noncomputable def c330tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfce0f0c0ce33383ce3ff7ffdfcf4cfdf3f40f2
noncomputable def c330t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c330tl c330tr
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c330t⟩
theorem c330tl_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tl.values = true := by
  decide +kernel
theorem c330tr_closed : every (GhostNGram.checkLocal c330M c330S 1) c330tr.values = true := by
  decide +kernel
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c330tl c330tr (by decide +kernel) c330tl_closed c330tr_closed
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 89589177
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4ff130f7c3d0cc40f100c00fc0ff0cf1
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30338cce3f380f2fcf7cfdfff43f2
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 1) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 1) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 89589197
noncomputable def c332t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33383c303c8f3dfcf40cef0f4cf130f433100c00fc03c433d
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c332t⟩
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 1) c332t.values = true := by
  decide +kernel
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 153588817
noncomputable def c333tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7c3d0cf4f3d33c4ff100c033103c4c3d
noncomputable def c333tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30338cce3f380f2f3f43fdfff43f2
noncomputable def c333t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c333tl c333tr
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c333t⟩
theorem c333tl_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tl.values = true := by
  decide +kernel
theorem c333tr_closed : every (GhostNGram.checkLocal c333M c333S 1) c333tr.values = true := by
  decide +kernel
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c333tl c333tr (by decide +kernel) c333tl_closed c333tr_closed
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 217588817
noncomputable def c334t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce0f0c0f23cf7f3d0338c3df0f40f100c033133c433d
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c334t⟩
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 1) c334t.values = true := by
  decide +kernel
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 7961588817
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf33383c303c8f3dfcf40cef0f4cf130f433100c033003c433d
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 20761588817
noncomputable def c336tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3d30f7c3d0cf4cf10fc433100c03f003c4ff1
noncomputable def c336tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3ce3f383c303c80cef3f4ffdfff4cce
noncomputable def c336t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c336tl c336tr
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c336t⟩
theorem c336tl_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tl.values = true := by
  decide +kernel
theorem c336tr_closed : every (GhostNGram.checkLocal c336M c336S 1) c336tr.values = true := by
  decide +kernel
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c336tl c336tr (by decide +kernel) c336tl_closed c336tr_closed
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 409588817
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d3fc4c3df0f40f100c03300cc4cf1
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccce3f380f2fcf7cfdfff40ce
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 1) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 1) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 473588817
noncomputable def c338tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f4cf100c033103c4ff1
noncomputable def c338tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccce3f380f2fcf7cfdfff40ce
noncomputable def c338t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c338tl c338tr
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c338t⟩
theorem c338tl_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tl.values = true := by
  decide +kernel
theorem c338tr_closed : every (GhostNGram.checkLocal c338M c338S 1) c338tr.values = true := by
  decide +kernel
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c338tl c338tr (by decide +kernel) c338tl_closed c338tr_closed
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 537588817
noncomputable def c339tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf4cf100c033103c4ff1
noncomputable def c339tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33338fce030c0f2f3f7ffd0cc80ce
noncomputable def c339t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c339tl c339tr
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c339t⟩
theorem c339tl_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tl.values = true := by
  decide +kernel
theorem c339tr_closed : every (GhostNGram.checkLocal c339M c339S 1) c339tr.values = true := by
  decide +kernel
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c339tl c339tr (by decide +kernel) c339tl_closed c339tr_closed
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 601588817
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf4cf100c033103c4ff1
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f380030c0c0cef3f7ffd03c8cce
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 1) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 1) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 729588837
noncomputable def c341tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc43f310f330cf0c0c33003313003303f0c3fc300f0000c30030c33c0c30c
noncomputable def c341tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03dfc0f4303d33fc4fff1cc0f4fcf130fc4f0f1303c430f10f3c4f3f1
noncomputable def c341tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c341tll c341tlr
noncomputable def c341trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fdcfff7fcfdfc3f73cfdccff4ff3dffcf7f33d0ccf4f33d0fcf730fd
noncomputable def c341trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce00fccf3ce3f338c3ce33f38f0ce03338c0ce033c800ce0c3383cce
noncomputable def c341tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c341trl c341trr
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0x3c3300), c341t⟩
theorem c341tll_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tll.values = true := by
  decide +kernel
theorem c341tlr_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tlr.values = true := by
  decide +kernel
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c341tll c341tlr (by decide +kernel) c341tll_closed c341tlr_closed
theorem c341trl_closed : every (GhostNGram.checkLocal c341M c341S 2) c341trl.values = true := by
  decide +kernel
theorem c341trr_closed : every (GhostNGram.checkLocal c341M c341S 2) c341trr.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 2) c341tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c341trl c341trr (by decide +kernel) c341trl_closed c341trr_closed
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 2) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 729588877
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f40f133c7cf1f0c433100c0ccc30c7f31
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0ce333bcce03cb00e0cf4f3dfcf730e
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 1) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 1) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 729588937
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f30338ccefcf433d3cf40f230f40f133c4ccc00c030c0cc7c3d
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 729588957
noncomputable def c344t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33383f303c8f3dfcf40cef0f4cf130f433100c0ccc03c433d
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c344t⟩
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 1) c344t.values = true := by
  decide +kernel
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 729588977
noncomputable def c345tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4f31fcc40f130c7c3100c0ccc00c4331
noncomputable def c345tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0ce333bccefcf40f2f0f433d3cf430e
noncomputable def c345t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c345tl c345tr
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c345t⟩
theorem c345tl_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tl.values = true := by
  decide +kernel
theorem c345tr_closed : every (GhostNGram.checkLocal c345M c345S 1) c345tr.values = true := by
  decide +kernel
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c345tl c345tr (by decide +kernel) c345tl_closed c345tr_closed
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 729589037
noncomputable def c346tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f4cf13fc43313ff3ffc03c4cfcf0f3f3cf3c0030f0c3f30ffc3cfc
noncomputable def c346tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33f3bfcef3380ce33383cefff7cfd3ff7f3d0cf4f3d33f40f2
noncomputable def c346t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c346tl c346tr
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c346t⟩
theorem c346tl_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tl.values = true := by
  decide +kernel
theorem c346tr_closed : every (GhostNGram.checkLocal c346M c346S 1) c346tr.values = true := by
  decide +kernel
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c346tl c346tr (by decide +kernel) c346tl_closed c346tr_closed
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 729589057
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33383f303c8f3dfcf40cef0f4cf130f433100c0cfc03c433d
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 729589077
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc0ce333bc0efcf40f2fc3833d30f7c3d03c403033f033133c4f3d
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 729589137
noncomputable def c349tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3d33c43f13fc4ffc0cc4cfc00c03f00ff00f1
noncomputable def c349tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f383f30338cce0f38ffdfff4cfd3cf7f3df3f40f2
noncomputable def c349t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c349tl c349tr
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349tl_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tl.values = true := by
  decide +kernel
theorem c349tr_closed : every (GhostNGram.checkLocal c349M c349S 1) c349tr.values = true := by
  decide +kernel
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c349tl c349tr (by decide +kernel) c349tl_closed c349tr_closed
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 729589157
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4ff130f7c3d0cc40f100c0cfc3ff0cf1
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0ce3338fcefff40f2fcf7cfd0ff43f2
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 1) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 1) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 729589177
noncomputable def c351tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf4ff130f7c3d0cc40f100c0cfc3ff0cf1
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333383ce3f380f2fcf7cfdfff40ce
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c351t⟩
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tl.values = true := by
  decide +kernel
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 1) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 1) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 793588817
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7c3d0cf4f3d33c4ff100c033103c4c3d
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f333383ce3f380f2f3f4ffdfff40ce
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 857588817
noncomputable def c353t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcce0fcc0f23cf7f3d0338c3df0f40f100c033133c433d
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c353t⟩
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 1) c353t.values = true := by
  decide +kernel
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 1049588817
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d3cf4ff130f7c3d03c4cf100c03f00cc43f1
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccce0f38fcefff40f233f7cfd3ff40ce
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 1113588817
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf4c3df0f433d33c43f100c033103c4ff1
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccce0f38fcefff40f233f7cfd3ff40ce
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 1177588817
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3d30f7c3d0cf4cf100c033103c4ff1
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce3f383f2f3f7ffd03c80ce
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 1241588817
noncomputable def c357tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4c3df0f4cf100c033103c4ff1
noncomputable def c357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcccce3f380f2fcf7cfdfff40ce
noncomputable def c357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c357tl c357tr
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c357t⟩
theorem c357tl_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tl.values = true := by
  decide +kernel
theorem c357tr_closed : every (GhostNGram.checkLocal c357M c357S 1) c357tr.values = true := by
  decide +kernel
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c357tl c357tr (by decide +kernel) c357tl_closed c357tr_closed
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 90388857
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3d0c080ce30c7c3100c000c00c40f1
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 90388877
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30c080ce000cc3d00c000c03c4002
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 90388897
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0ce000cc3d00c000c03c4302
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 90389077
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30f0c3c338f02033b0030c08c3d30080f100c003cc3c7302
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 1434388817
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03080ce030cc3d00c00f100f4302
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 218388817
noncomputable def c363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc300380ce000c00200c00f130f4302
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c363t⟩
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  decide +kernel
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 1562388817
noncomputable def c364t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf03380c330f403003c4302
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c364t⟩
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  decide +kernel
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 730388857
noncomputable def c365t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cf0ce03cff02cc08f020338c3d03c70f130c40303033031f0c4302
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c365t⟩
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  decide +kernel
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 730388937
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30203380f100c000c3030c3d
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 730389057
noncomputable def c367t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc30203380f100c0c3cf0c4c3d
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c367t⟩
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  decide +kernel
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 730389137
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43fc3ff00fc00c03f030f0cfc
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ce03cc30230f4cfd3ff40ce
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 730389177
noncomputable def c369t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30c080ce03c403030f0c3d
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c369t⟩
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  decide +kernel
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 858388817
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3302c008c020c08c3d00c00f1c3c4002
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f300cf03303cc0ce003b00e303b0ce
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 2202388817
noncomputable def c371tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9549c680002a5273a000004a8c09d188003ab18c62000eac400000095168c6a0001234002800048d346a0001236316000018000000000600d1600001800000000ca040688003ab1
noncomputable def c371tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2318aa52946001d294a5180e8aa529468c62954a5180072a529467462a94a518007255294603a2954a519d18812a946000c04aa5180e8812a9468c6204aa519d18a552946
noncomputable def c371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77932346) c371tll c371tlr
noncomputable def c371trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1c04aa32c0e8812a8cb746200262ac00300098ab03a200262ae31880098ab7462000189e318800955601a2000189c06880095567463294a51a318ca529467462002555a3188000627
noncomputable def c371trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d18ca528cb8c63294a32c0074a528cb7462a94a32e318aa528cb03a3294a32e318a5528cb001ca94a32c0e8a5528cb8c6204aa32c00725528cb7462954a32c0e8aa528cb
noncomputable def c371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1999442716875) c371trl c371trr
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 62489176390) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x25292a524aa404a80048000), (unpackWindows 7 3 5 0x118c5d1881d101a200380030000), c371t⟩
theorem c371tll_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tll.values = true := by
  decide +kernel
theorem c371tlr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tlr.values = true := by
  decide +kernel
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77932346) c371tll c371tlr (by decide +kernel) c371tll_closed c371tlr_closed
theorem c371trl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371trl.values = true := by
  decide +kernel
theorem c371trr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371trr.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1999442716875) c371trl c371trr (by decide +kernel) c371trl_closed c371trr_closed
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 62489176390) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 155188817
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d3cf7cf103c4cf130f43313cc4c3100c0031f0c7f31
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf338003fc380ce333bc0e0c3800e00083023038f0e
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 1563188817
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0300c03030030c0302000c000f10c0f400ce
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 475188817
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3df3c4c3df0f4f31fcc4c3100c0031f0c40f1
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce000ff0e0338ccef03830e0c0800e3038f0e
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 795188817
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf7cf130f7c3d3cc7f3100c0c31f0c40f1
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce00cff0e0338ccef03830e0c0800e3038f0e
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 2203188817
noncomputable def c376tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5294a260000002d8580003294a26000005b0c0a3398003bb99ce6000eee400052943029cee0001634002800058d8cee000163673700001800000000060233700001800000000ca053198003bb9
noncomputable def c376tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x98d294a4e8ce6ca5293a739b294a4e0262ca5293a339ad94a4e9ce6b652939319b294a4e0262b65293a339816ca4e9ce605b2938098816ca4e0012ca52918004d294a464c6605b2939319ad94a4e
noncomputable def c376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1255754310) c376tll c376tlr
noncomputable def c376trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2739800b9b30262002e6ce339800b9b34c660001cbc004b29489b00134a5226e739800072f00014a1920e739800b65e0000b61920d319800b65e8ce74a5293a739d294a4e8ce6002d978004816c89b
noncomputable def c376trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8ce74a5274e739d2949d302634a5274e339b2949d39ce6ca5274d319d2949d30262ca5274e339ad949d39ce6b65274c098ad949d38ce605b274e739816c9d34c66b65274d319b2949d3
noncomputable def c376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1312516655571) c376trl c376trr
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1312601754190) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x294a32945b2805b00058000), (unpackWindows 6 3 5 0x2739c6734c6604c40048000), c376t⟩
theorem c376tll_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tll.values = true := by
  decide +kernel
theorem c376tlr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tlr.values = true := by
  decide +kernel
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1255754310) c376tll c376tlr (by decide +kernel) c376tll_closed c376tlr_closed
theorem c376trl_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trl.values = true := by
  decide +kernel
theorem c376trr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376trr.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 2) c376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1312516655571) c376trl c376trr (by decide +kernel) c376trl_closed c376trr_closed
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 2) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1312601754190) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 3867508897
noncomputable def c377tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ccfcf3033cc3c333f0ccccf3330f00c3333030000c030300c3c330cc
noncomputable def c377tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc032f00cbc3fdc0ff4c3fdc00c8c0fdf03f400fdc03c4303dc03f403fd
noncomputable def c377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c377tll c377tlr
noncomputable def c377trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff2c3fc8f3f20cfcb33f2fcfcb03f230fcbc332c0cc8c33200fcbc3f2
noncomputable def c377trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3033fc0cfc0338c00ff003ffff2c003b3ff2f3fc83ff23ffc800ce
noncomputable def c377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c377trl c377trr
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c377t⟩
theorem c377tll_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tll.values = true := by
  decide +kernel
theorem c377tlr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tlr.values = true := by
  decide +kernel
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c377tll c377tlr (by decide +kernel) c377tll_closed c377tlr_closed
theorem c377trl_closed : every (GhostNGram.checkLocal c377M c377S 2) c377trl.values = true := by
  decide +kernel
theorem c377trr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377trr.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 2) c377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c377trl c377trr (by decide +kernel) c377trl_closed c377trr_closed
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 2) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 7707508897
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3330fcc03c4cf000c0c303cc0ff0
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33c3f203f43fd0cc80ce
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 8987508897
noncomputable def c379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cc4fcc30c7c3133c0ff000c0c303cc0ccc
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd3cf7f3d03f4c3d03c7cf1ffc7c3d
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c379tll c379tlr
noncomputable def c379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c383f2fff40320cc800e
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cfc03f30fc33cfce0338ccef33bfce
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c379t⟩
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tll.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379trl.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 10267508897
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d33f4ccc3f300f1f3c0ff000c3c3033c3ff0
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c3cec03f0cf3cc83f23ff4c320cc80ce
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 15387508897
noncomputable def c381tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc4c31f0c4fcc3333cccff30ff033c3cf03cc003030c3c30fcc3ff0
noncomputable def c381tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff7cfd0ff70fdfcf40fd33f7c3dffc4c3df3c40f1c3c4cf13fc4f3d
noncomputable def c381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c381tll c381tlr
noncomputable def c381trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303800ec038ff20fcb3f2ffc8f320ccb33230cbffd00cb032f0cbf32
noncomputable def c381trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff33fc3fffcecf38fcec0ffccec338ccefc3830ecc38f0e03383ce
noncomputable def c381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c381trl c381trr
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c381t⟩
theorem c381tll_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tll.values = true := by
  decide +kernel
theorem c381tlr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tlr.values = true := by
  decide +kernel
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c381tll c381tlr (by decide +kernel) c381tll_closed c381tlr_closed
theorem c381trl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381trl.values = true := by
  decide +kernel
theorem c381trr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381trr.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c381trl c381trr (by decide +kernel) c381trl_closed c381trr_closed
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 16667508897
noncomputable def c382tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf303cf00cfc03ff03ccc0ff30000c0f0303f0c030f0
noncomputable def c382tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3200ff40ffd0c0c830fd003c4303d0f0f43cfd
noncomputable def c382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16332) c382tll c382tlr
noncomputable def c382trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc38c30eccc38cf0ecc038cc0e03cc80ff23003b3c0e
noncomputable def c382trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff303fcccff30fff33cecc33b3cce00f3b3fce
noncomputable def c382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c382trl c382trr
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c382t⟩
theorem c382tll_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tll.values = true := by
  decide +kernel
theorem c382tlr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tlr.values = true := by
  decide +kernel
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16332) c382tll c382tlr (by decide +kernel) c382tll_closed c382tlr_closed
theorem c382trl_closed : every (GhostNGram.checkLocal c382M c382S 2) c382trl.values = true := by
  decide +kernel
theorem c382trr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382trr.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 2) c382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c382trl c382trr (by decide +kernel) c382trl_closed c382trr_closed
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 2) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 20507508897
noncomputable def c383t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff03383320fcb03f30f4fcc03c4ff000c0cf033303fd
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  decide +kernel
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 21787508897
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cf7f3d30f4cf13fc7c3d3f30ff03330f3000c0c3033c00f1
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ffc0fccce3f3b33f0c383320fcbffdf3f43fd00c80ce
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 3867509097
noncomputable def c385tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c3fcf00c3c33f30ffcc3f0f0ff0c03c30cf0c33030000c03030fc0c03f30
noncomputable def c385tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3fc0fff033fccf3f3fcfcccff330fcfc3f3fff0fcfc33ff00c3f03cfc
noncomputable def c385tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c385tlll c385tllr
noncomputable def c385tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff4f3fd3f3f40cfdf33f7fcfd3c3f400fdf03f4303dffff000f10f0f7f0fd
noncomputable def c385tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3323ccc8fc32030cbcc32ff0cbc0323c0cbfffdf3ff4fffd000cbf032
noncomputable def c385tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c385tlrl c385tlrr
noncomputable def c385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c385tll c385tlr
noncomputable def c385trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0038300efffcbcff23ffc8000efcfcbc3f23cfcbff32f3cc8ff3200fc80ff2
noncomputable def c385trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f0e3fc3bcf0eff0380f0e0fc383c0ecf0380c0e3c03bf00ef3038fc0e
noncomputable def c385trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c385trll c385trlr
noncomputable def c385trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcefff383fcefcf3bcfcecff3833ceccf3bccce0033bc0cef0f38f3ce
noncomputable def c385trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3cf3cf3f33ffccffcf3fff0f3c33ffc0ffc03cfc0f3fc3ff0cf
noncomputable def c385trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c385trrl c385trrr
noncomputable def c385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261902) c385trl c385trr
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 6 3 2 0xfcfcc3f00), c385t⟩
theorem c385tlll_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tlll.values = true := by
  decide +kernel
theorem c385tllr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tllr.values = true := by
  decide +kernel
theorem c385tll_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c385tlll c385tllr (by decide +kernel) c385tlll_closed c385tllr_closed
theorem c385tlrl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tlrl.values = true := by
  decide +kernel
theorem c385tlrr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tlrr.values = true := by
  decide +kernel
theorem c385tlr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c385tlrl c385tlrr (by decide +kernel) c385tlrl_closed c385tlrr_closed
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c385tll c385tlr (by decide +kernel) c385tll_closed c385tlr_closed
theorem c385trll_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trll.values = true := by
  decide +kernel
theorem c385trlr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trlr.values = true := by
  decide +kernel
theorem c385trl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c385trll c385trlr (by decide +kernel) c385trll_closed c385trlr_closed
theorem c385trrl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trrl.values = true := by
  decide +kernel
theorem c385trrr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trrr.values = true := by
  decide +kernel
theorem c385trr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c385trrl c385trrr (by decide +kernel) c385trrl_closed c385trrr_closed
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261902) c385trl c385trr (by decide +kernel) c385trl_closed c385trr_closed
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 8987509097
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c0ce0cc83f2f03cf3d03c4c3d33f003033c0ff03ff03fd
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 10267509097
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3d03f4ffc03c4c3d33c0ff000c0c303cc0cfc
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3c0cef03ff0f0038c0e00c83320fc8f0e
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 15387509097
noncomputable def c388tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3133f0ffcf0c4cf000c0c303cc0ff0
noncomputable def c388tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdfcf40fdf3f7c3df3c7ff130f4f3d
noncomputable def c388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c388tll c388tlr
noncomputable def c388trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ef03830e3c3800e00c83320fc8c0e
noncomputable def c388trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fffce333bcce3f3bc3f
noncomputable def c388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c388trl c388trr
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c388t⟩
theorem c388tll_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tll.values = true := by
  decide +kernel
theorem c388tlr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tlr.values = true := by
  decide +kernel
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c388tll c388tlr (by decide +kernel) c388tll_closed c388tlr_closed
theorem c388trl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388trl.values = true := by
  decide +kernel
theorem c388trr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388trr.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c388trl c388trr (by decide +kernel) c388trl_closed c388trr_closed
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 16667509097
noncomputable def c389tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x4b8e08f158259aed3c579ae6bb40000139a9d0000000ca04002800048d0001c666a762bdcb35cf0000f5e333622bd8012cf0000fc6663500000000180000e00272e000381398d4000f2e333622bdd735cf0
noncomputable def c389tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1e35e3179c07880095e701e32e3179c003825c6463c5609736c8f15e6bcdb2000f9af1918078cb35e2e3c5600024980788012e2e00012e32c7800033353820001c658e08000000971600015e32c78078d735e2e
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41112450) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x66bc04b99ae412cf19902735cd659a8012af192e300048000), (unpackWindows 4 3 5 0x1e278ac0038000), c389t⟩
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tl.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 2) c389tr.values = true := by
  decide +kernel
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 2) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41112450) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 20507509097
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff03383320fcbc3f30f4ffc03c4ff000c0cf033f03fd
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 21787509097
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f130f4cfc00c0cf03fc0ffc
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc0ce3ff43320fc83ce
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part166
