import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part170
noncomputable def c2921M : Machine 4 := unpackMachine4 21518309217
noncomputable def c2921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c383cd0c08c0e3fc00f100c00f033c03f1
noncomputable def c2921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ffcccf0f33f38033c0cf3f3
noncomputable def c2921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2921tl c2921tr
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2921t⟩
theorem c2921tl_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tl.values = true := by
  decide +kernel
theorem c2921tr_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tr.values = true := by
  decide +kernel
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2921tl c2921tr (by decide +kernel) c2921tl_closed c2921tr_closed
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 22798309217
noncomputable def c2922tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13fc3ff003c7cf000c00f033c03f0
noncomputable def c2922tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303bfcd0c083cd0fc4ff1ffc4fcd
noncomputable def c2922tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2922tll c2922tlr
noncomputable def c2922trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333f3bfce00cccce0c38f0efc3bcce
noncomputable def c2922trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ff3f303cf0f30fcf03f
noncomputable def c2922tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2922trl c2922trr
noncomputable def c2922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2922tl c2922tr
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2922t⟩
theorem c2922tll_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tll.values = true := by
  decide +kernel
theorem c2922tlr_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tlr.values = true := by
  decide +kernel
theorem c2922tl_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2922tll c2922tlr (by decide +kernel) c2922tll_closed c2922tlr_closed
theorem c2922trl_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922trl.values = true := by
  decide +kernel
theorem c2922trr_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922trr.values = true := by
  decide +kernel
theorem c2922tr_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2922trl c2922trr (by decide +kernel) c2922trl_closed c2922trr_closed
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2922tl c2922tr (by decide +kernel) c2922tl_closed c2922tr_closed
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 24078309217
noncomputable def c2923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c38cc20c080c23f080f10fc4cf000c00f03fc03cd
noncomputable def c2923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ffc0fc33fccff333c3cf0333f380330ccf3f3
noncomputable def c2923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2923tl c2923tr
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2923t⟩
theorem c2923tl_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923tl.values = true := by
  decide +kernel
theorem c2923tr_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923tr.values = true := by
  decide +kernel
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2923tl c2923tr (by decide +kernel) c2923tl_closed c2923tr_closed
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 1038629217
noncomputable def c2924t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc33230380f100c0cf03fc03cd
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2924t⟩
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  decide +kernel
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 2318789217
noncomputable def c2925tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cdf03c433f1fcfc730f0000c300300c3c000f1
noncomputable def c2925tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00f3c33bf0ce300cc300e03cc8ff32ffccb300e
noncomputable def c2925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c2925tl c2925tr
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2925t⟩
theorem c2925tl_closed : every (GhostNGram.checkLocal c2925M c2925S 2) c2925tl.values = true := by
  decide +kernel
theorem c2925tr_closed : every (GhostNGram.checkLocal c2925M c2925S 2) c2925tr.values = true := by
  decide +kernel
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 2) c2925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c2925tl c2925tr (by decide +kernel) c2925tl_closed c2925tr_closed
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 2318949217
noncomputable def c2926tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf32f03c403cdf0f3730f0000c300300c3c000f1
noncomputable def c2926tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c00f3c33bf0ce300cc300effcc833f2fcfcb300e
noncomputable def c2926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c2926tl c2926tr
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c2926t⟩
theorem c2926tl_closed : every (GhostNGram.checkLocal c2926M c2926S 2) c2926tl.values = true := by
  decide +kernel
theorem c2926tr_closed : every (GhostNGram.checkLocal c2926M c2926S 2) c2926tr.values = true := by
  decide +kernel
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 2) c2926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c2926tl c2926tr (by decide +kernel) c2926tl_closed c2926tr_closed
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 1039109237
noncomputable def c2927t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff30cc8c0ec0cc3cc03c400c00c0cf003303cd
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2927t⟩
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  decide +kernel
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 1039109257
noncomputable def c2928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc332303b03303c40cd00c0cf00f303cd
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2928t⟩
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928t.values = true := by
  decide +kernel
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 1039109337
noncomputable def c2929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcccf3cfcf3333c3b033c3cc33203c43cd3fc00300cc0cf00f30c0e
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2929t⟩
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  decide +kernel
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 1039109377
noncomputable def c2930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc0ec0cccf303c43cd00c0cf00f30332
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2930t⟩
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  decide +kernel
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 4879429217
noncomputable def c2931tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281ad54001f300055266fcc05414001f360b550007cc0000000006000004d87180000a00266a21550007cc0
noncomputable def c2931tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb37e6aa615a80f9aa9ad6a03e6aa550a80f9aa9000004cd856aa800f9aa9016a03e6aa4b5a80f9aa9
noncomputable def c2931tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51262081) c2931tll c2931tlr
noncomputable def c2931trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d6a001d59aaa8000954e542a001d598002cd8750e82ac0000e08000266c382000a0001438aa801337b2
noncomputable def c2931trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d5404ce0fc055266c81f54140002c9e155000081fad6a001d59805aa66f5660154000120eb55000081f
noncomputable def c2931tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2292036171110) c2931trl c2931trr
noncomputable def c2931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931315180418) c2931tl c2931tr
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4cd337a66c0013361c0038000), (unpackWindows 13 3 5 0x56b5856a5ad550a80b5aaa15aaa15516aa541402a80028000), c2931t⟩
theorem c2931tll_closed : every (GhostNGram.checkLocal c2931M c2931S 2) c2931tll.values = true := by
  decide +kernel
theorem c2931tlr_closed : every (GhostNGram.checkLocal c2931M c2931S 2) c2931tlr.values = true := by
  decide +kernel
theorem c2931tl_closed : every (GhostNGram.checkLocal c2931M c2931S 2) c2931tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51262081) c2931tll c2931tlr (by decide +kernel) c2931tll_closed c2931tlr_closed
theorem c2931trl_closed : every (GhostNGram.checkLocal c2931M c2931S 2) c2931trl.values = true := by
  decide +kernel
theorem c2931trr_closed : every (GhostNGram.checkLocal c2931M c2931S 2) c2931trr.values = true := by
  decide +kernel
theorem c2931tr_closed : every (GhostNGram.checkLocal c2931M c2931S 2) c2931tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2292036171110) c2931trl c2931trr (by decide +kernel) c2931trl_closed c2931trr_closed
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 2) c2931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931315180418) c2931tl c2931tr (by decide +kernel) c2931tl_closed c2931tr_closed
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
noncomputable def c2932M : Machine 4 := unpackMachine4 6159429217
noncomputable def c2932tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca07b750009de0c75400277815860009de001549ac7720b750009de00000000060000055c7180000a0026aa2f750009de0
noncomputable def c2932tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eac013beb1c76e04eeea558e813bba9000b58eeea6f7b813bba9000004d5c5405b813bba92dee04eeea7b7b813bba9
noncomputable def c2932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59650689) c2932tll c2932tlr
noncomputable def c2932trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbab0000120d58e800956e016e9ac55b80550000483bdee00255bbb7b800956e000a0001438002d5c750e2dee00255bb1db800956e
noncomputable def c2932trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2eac00096575618000309caa901358bb2dd404d711fb750000c27c330000120c05526ae91fbdd4000309f1d50000c27
noncomputable def c2932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4031900550275) c2932trl c2932trr
noncomputable def c2932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40559490) c2932tl c2932tr
noncomputable def c2932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9aa6b14d5c0026ae38000), (unpackWindows 15 3 5 0xac76eac63b7edef7bdcb7b80b756198eabb755eea2dd402a80028000), c2932t⟩
theorem c2932tll_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tll.values = true := by
  decide +kernel
theorem c2932tlr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tlr.values = true := by
  decide +kernel
theorem c2932tl_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59650689) c2932tll c2932tlr (by decide +kernel) c2932tll_closed c2932tlr_closed
theorem c2932trl_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932trl.values = true := by
  decide +kernel
theorem c2932trr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932trr.values = true := by
  decide +kernel
theorem c2932tr_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4031900550275) c2932trl c2932trr (by decide +kernel) c2932trl_closed c2932trr_closed
theorem c2932t_closed : every (GhostNGram.checkLocal c2932M c2932S 2) c2932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40559490) c2932tl c2932tr (by decide +kernel) c2932tl_closed c2932tr_closed
noncomputable def c2932 : VerifiedNonhalting4 := ⟨c2932M,
  GhostNGram.check_neverHalts c2932M c2932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2932t_closed)⟩
noncomputable def c2933M : Machine 4 := unpackMachine4 8719429217
noncomputable def c2933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cd0cc80f10fc40cd03c0cf000c0c303cc0ff0
noncomputable def c2933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fc0cf3333c38cce3f3b0f3
noncomputable def c2933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2933tl c2933tr
noncomputable def c2933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2933t⟩
theorem c2933tl_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933tl.values = true := by
  decide +kernel
theorem c2933tr_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933tr.values = true := by
  decide +kernel
theorem c2933t_closed : every (GhostNGram.checkLocal c2933M c2933S 1) c2933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2933tl c2933tr (by decide +kernel) c2933tl_closed c2933tr_closed
noncomputable def c2933 : VerifiedNonhalting4 := ⟨c2933M,
  GhostNGram.check_neverHalts c2933M c2933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2933t_closed)⟩
noncomputable def c2934M : Machine 4 := unpackMachine4 21519429217
noncomputable def c2934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c383cd0cc8c0e3fc00f100c00f033c03f1
noncomputable def c2934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff33fc3ff0f33f3b033cccf3f3
noncomputable def c2934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2934tl c2934tr
noncomputable def c2934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2934t⟩
theorem c2934tl_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tl.values = true := by
  decide +kernel
theorem c2934tr_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934tr.values = true := by
  decide +kernel
theorem c2934t_closed : every (GhostNGram.checkLocal c2934M c2934S 1) c2934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2934tl c2934tr (by decide +kernel) c2934tl_closed c2934tr_closed
noncomputable def c2934 : VerifiedNonhalting4 := ⟨c2934M,
  GhostNGram.check_neverHalts c2934M c2934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2934t_closed)⟩
noncomputable def c2935M : Machine 4 := unpackMachine4 22799429217
noncomputable def c2935tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13fc3ff003c7cf000c00f033c03f0
noncomputable def c2935tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303bfcd0cc83cd0fc4ff1ffc4fcd
noncomputable def c2935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2935tll c2935tlr
noncomputable def c2935trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccfceff38cce0c38f0efc3bcce
noncomputable def c2935trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ff3f303cf0f30fcf03f
noncomputable def c2935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2935trl c2935trr
noncomputable def c2935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2935tl c2935tr
noncomputable def c2935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2935t⟩
theorem c2935tll_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tll.values = true := by
  decide +kernel
theorem c2935tlr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tlr.values = true := by
  decide +kernel
theorem c2935tl_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2935tll c2935tlr (by decide +kernel) c2935tll_closed c2935tlr_closed
theorem c2935trl_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935trl.values = true := by
  decide +kernel
theorem c2935trr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935trr.values = true := by
  decide +kernel
theorem c2935tr_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2935trl c2935trr (by decide +kernel) c2935trl_closed c2935trr_closed
theorem c2935t_closed : every (GhostNGram.checkLocal c2935M c2935S 1) c2935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2935tl c2935tr (by decide +kernel) c2935tl_closed c2935tr_closed
noncomputable def c2935 : VerifiedNonhalting4 := ⟨c2935M,
  GhostNGram.check_neverHalts c2935M c2935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2935t_closed)⟩
noncomputable def c2936M : Machine 4 := unpackMachine4 1039589217
noncomputable def c2936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3cf3f33c3b033cccc3cd0cc8ff000c0cf003c4c0e
noncomputable def c2936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2936t⟩
theorem c2936t_closed : every (GhostNGram.checkLocal c2936M c2936S 1) c2936t.values = true := by
  decide +kernel
noncomputable def c2936 : VerifiedNonhalting4 := ⟨c2936M,
  GhostNGram.check_neverHalts c2936M c2936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2936t_closed)⟩
noncomputable def c2937M : Machine 4 := unpackMachine4 1039749217
noncomputable def c2937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf3f3c0ccc0e3c3b33303c83cd0cc8ff000c0cf003c43f2
noncomputable def c2937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2937t⟩
theorem c2937t_closed : every (GhostNGram.checkLocal c2937M c2937S 1) c2937t.values = true := by
  decide +kernel
noncomputable def c2937 : VerifiedNonhalting4 := ⟨c2937M,
  GhostNGram.check_neverHalts c2937M c2937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2937t_closed)⟩
noncomputable def c2938M : Machine 4 := unpackMachine4 4879909217
noncomputable def c2938tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30ad80fdaa8dab003f6aa000d80fdaa82ab603f6aa0aac00fdaa80000000060000030e9180000a0026aa30ac00fdaa8
noncomputable def c2938tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaac0009ac82ab6cbf6aa30adb2fdaa8dab6cbf6aa36ac32fdaa8000acbf6aa0aac32fdaa8c2b0cbf6aa000db2fdaa8
noncomputable def c2938tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3757426334376) c2938tllll c2938tlllr
noncomputable def c2938tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x776b1ac82ab09ac6b230ac26b1ac8dab09ac6b230a726b1ac8dab00026b2000726b1ac82a9c9ac6b236a726b1ac8
noncomputable def c2938tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5fb56150000000ca040001d23281000004d58570ac76b1ac8c29ddac6b236a776b1ac82ab1dac6b236ac76b1ac8
noncomputable def c2938tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732147948232) c2938tllrl c2938tllrr
noncomputable def c2938tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3344705821384) c2938tlll c2938tllr
noncomputable def c2938tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x555635de1561404d77841b50135de156d404d77855b55635db9015558d76e55855635db906d558d76e40550135de1
noncomputable def c2938tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b55fb5de156d47ed77840555fb5de156157ed77855851fb5de106d558d77855b55635de101547ed77841b51fb5de1
noncomputable def c2938tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1478901325281) c2938tlrll c2938tlrlr
noncomputable def c2938tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b55fb566d00017ed59b40555fb566d56157ed59b41b51fb566d00007ed59b40551fb566d56147ed59b55b51fb566d
noncomputable def c2938tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaac26ac91e000ac3a543b0ac000091edab0000247800076ac382c2b00000e0b6ac000038200009ab0e08002800050e
noncomputable def c2938tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1491796186733) c2938tlrrl c2938tlrrr
noncomputable def c2938tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1491796188641) c2938tlrl c2938tlrr
noncomputable def c2938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90398137) c2938tll c2938tlr
noncomputable def c2938trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x36ac00095562ab7dab2eab0adf6acbaadab7dab2eab6ac76acbaa000bdab2ea8aac76acbaac2b1dab2ea800df6acbaa
noncomputable def c2938trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30adf6b1556dab69ac555800df6b15562ab7dac5558aada6b1556c2b6002555b6ad800955600369ac555b0ada6b1556
noncomputable def c2938trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733768357206) c2938trlll c2938trllr
noncomputable def c2938trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x726ac95e2ab6cbf555b0adb2fd556dab6cbf555b6ad80fd556dab003f5558aad80fd556c2b603f555b6ac32fd556
noncomputable def c2938trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x30ac76ac95e2a9ddab257b0a776ac95eda9ddab257b6ac26ac95ec29c9ab257b6a726ac95ec2b09ab257800776ac95e
noncomputable def c2938trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732064041310) c2938trlrl c2938trlrr
noncomputable def c2938trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3757549753686) c2938trll c2938trlr
noncomputable def c2938trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14e901358b356d4000309c0555587c2703a404d62cc00055977170154000120d58900004830001561d20d5850000c27
noncomputable def c2938trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1b51fb5c4756257ed62cc1b50135c4756d404d711c0e95fb58b303a47ed62cd4e91fb58b356247ed62cd4e95fb58b3
noncomputable def c2938trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1479885936819) c2938trrll c2938trrlr
noncomputable def c2938trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15b55597ee30155565fb8d5855597ee306d5565fb8c1b50007ee306d57ed711d5b55fb5c475614001fb8d5b50007ee3
noncomputable def c2938trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x56d5565f1dd5b50007c775615565f1dd5b5559776f0155565ddbd585559776f06d5565ddbd5850007c77
noncomputable def c2938trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 89749359) c2938trrrl c2938trrrr
noncomputable def c2938trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1491729079367) c2938trrl c2938trrr
noncomputable def c2938tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3757147081054) c2938trl c2938trr
noncomputable def c2938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 733490104606) c2938tl c2938tr
noncomputable def c2938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xcbf407ed597bf6a7ed409af6b14d63dab135630e90013561c0038000), (unpackWindows 17 3 5 0x6d5bc2b6556c00ded58c2b055636a7614e2a9c00395b5036a561402a80028000), c2938t⟩
theorem c2938tllll_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tllll.values = true := by
  decide +kernel
theorem c2938tlllr_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tlllr.values = true := by
  decide +kernel
theorem c2938tlll_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3757426334376) c2938tllll c2938tlllr (by decide +kernel) c2938tllll_closed c2938tlllr_closed
theorem c2938tllrl_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tllrl.values = true := by
  decide +kernel
theorem c2938tllrr_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tllrr.values = true := by
  decide +kernel
theorem c2938tllr_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732147948232) c2938tllrl c2938tllrr (by decide +kernel) c2938tllrl_closed c2938tllrr_closed
theorem c2938tll_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3344705821384) c2938tlll c2938tllr (by decide +kernel) c2938tlll_closed c2938tllr_closed
theorem c2938tlrll_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tlrll.values = true := by
  decide +kernel
theorem c2938tlrlr_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tlrlr.values = true := by
  decide +kernel
theorem c2938tlrl_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1478901325281) c2938tlrll c2938tlrlr (by decide +kernel) c2938tlrll_closed c2938tlrlr_closed
theorem c2938tlrrl_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tlrrl.values = true := by
  decide +kernel
theorem c2938tlrrr_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tlrrr.values = true := by
  decide +kernel
theorem c2938tlrr_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1491796186733) c2938tlrrl c2938tlrrr (by decide +kernel) c2938tlrrl_closed c2938tlrrr_closed
theorem c2938tlr_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1491796188641) c2938tlrl c2938tlrr (by decide +kernel) c2938tlrl_closed c2938tlrr_closed
theorem c2938tl_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90398137) c2938tll c2938tlr (by decide +kernel) c2938tll_closed c2938tlr_closed
theorem c2938trlll_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938trlll.values = true := by
  decide +kernel
theorem c2938trllr_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938trllr.values = true := by
  decide +kernel
theorem c2938trll_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733768357206) c2938trlll c2938trllr (by decide +kernel) c2938trlll_closed c2938trllr_closed
theorem c2938trlrl_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938trlrl.values = true := by
  decide +kernel
theorem c2938trlrr_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938trlrr.values = true := by
  decide +kernel
theorem c2938trlr_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732064041310) c2938trlrl c2938trlrr (by decide +kernel) c2938trlrl_closed c2938trlrr_closed
theorem c2938trl_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3757549753686) c2938trll c2938trlr (by decide +kernel) c2938trll_closed c2938trlr_closed
theorem c2938trrll_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938trrll.values = true := by
  decide +kernel
theorem c2938trrlr_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938trrlr.values = true := by
  decide +kernel
theorem c2938trrl_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1479885936819) c2938trrll c2938trrlr (by decide +kernel) c2938trrll_closed c2938trrlr_closed
theorem c2938trrrl_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938trrrl.values = true := by
  decide +kernel
theorem c2938trrrr_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938trrrr.values = true := by
  decide +kernel
theorem c2938trrr_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 89749359) c2938trrrl c2938trrrr (by decide +kernel) c2938trrrl_closed c2938trrrr_closed
theorem c2938trr_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1491729079367) c2938trrl c2938trrr (by decide +kernel) c2938trrl_closed c2938trrr_closed
theorem c2938tr_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3757147081054) c2938trl c2938trr (by decide +kernel) c2938trl_closed c2938trr_closed
theorem c2938t_closed : every (GhostNGram.checkLocal c2938M c2938S 2) c2938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 733490104606) c2938tl c2938tr (by decide +kernel) c2938tl_closed c2938tr_closed
noncomputable def c2938 : VerifiedNonhalting4 := ⟨c2938M,
  GhostNGram.check_neverHalts c2938M c2938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2938t_closed)⟩
noncomputable def c2939M : Machine 4 := unpackMachine4 6159909217
noncomputable def c2939tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040001d23281575400277831d50009de056180027783aac26b1dc8bdd400277800028009aa80000000060000038e91802ab09ac7723b750009de0
noncomputable def c2939tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55563bee1575558efb8558e813bba92ab004efac7aac013beb1c76e04eeea4aae813bba9bdee04eeea7b7b813bba9576e04eeea7aae813bba9
noncomputable def c2939tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1267477) c2939tll c2939tlr
noncomputable def c2939trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x154000120eeac0000483563a00255b8aaea6b156eeaba9ac55bbb7b800956e576e00255b8002b8e950e00009ab8e08002800050ebdee00255bb1db800956e
noncomputable def c2939trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15d50135c47eab0002595d5860000c270155571f09d58901358bbbdd4000309fb750000c27c330000120c00055c74832ab09aba47f1d50000c27
noncomputable def c2939tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4031900550275) c2939trl c2939trr
noncomputable def c2939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3424521535201) c2939tl c2939tr
noncomputable def c2939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4d5358a6ae71d20026ae38000), (unpackWindows 17 3 5 0x2b1deaba5577aac1558c76eaedfb7bdef756198ea95d576eabdd402a80028000), c2939t⟩
theorem c2939tll_closed : every (GhostNGram.checkLocal c2939M c2939S 2) c2939tll.values = true := by
  decide +kernel
theorem c2939tlr_closed : every (GhostNGram.checkLocal c2939M c2939S 2) c2939tlr.values = true := by
  decide +kernel
theorem c2939tl_closed : every (GhostNGram.checkLocal c2939M c2939S 2) c2939tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1267477) c2939tll c2939tlr (by decide +kernel) c2939tll_closed c2939tlr_closed
theorem c2939trl_closed : every (GhostNGram.checkLocal c2939M c2939S 2) c2939trl.values = true := by
  decide +kernel
theorem c2939trr_closed : every (GhostNGram.checkLocal c2939M c2939S 2) c2939trr.values = true := by
  decide +kernel
theorem c2939tr_closed : every (GhostNGram.checkLocal c2939M c2939S 2) c2939tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4031900550275) c2939trl c2939trr (by decide +kernel) c2939trl_closed c2939trr_closed
theorem c2939t_closed : every (GhostNGram.checkLocal c2939M c2939S 2) c2939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3424521535201) c2939tl c2939tr (by decide +kernel) c2939tl_closed c2939tr_closed
noncomputable def c2939 : VerifiedNonhalting4 := ⟨c2939M,
  GhostNGram.check_neverHalts c2939M c2939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2939t_closed)⟩
noncomputable def c2940M : Machine 4 := unpackMachine4 8719909217
noncomputable def c2940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc8c0e0fc40cd0f343f03fc0f3000c0c3033c00f1
noncomputable def c2940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f3f3c03f30fcccc0f33338fcec0cf0f3
noncomputable def c2940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2940tl c2940tr
noncomputable def c2940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2940t⟩
theorem c2940tl_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tl.values = true := by
  decide +kernel
theorem c2940tr_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940tr.values = true := by
  decide +kernel
theorem c2940t_closed : every (GhostNGram.checkLocal c2940M c2940S 1) c2940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2940tl c2940tr (by decide +kernel) c2940tl_closed c2940tr_closed
noncomputable def c2940 : VerifiedNonhalting4 := ⟨c2940M,
  GhostNGram.check_neverHalts c2940M c2940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2940t_closed)⟩
noncomputable def c2941M : Machine 4 := unpackMachine4 9999909217
noncomputable def c2941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf20ccbf3200c830d0f37c3203c4c313cc43f000c0cf03fc03f1
noncomputable def c2941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf333f3cfcc3f3f3c03f0cf03cf033cccccce3038f0e3f3b0f3
noncomputable def c2941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c2941tl c2941tr
noncomputable def c2941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2941t⟩
theorem c2941tl_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tl.values = true := by
  decide +kernel
theorem c2941tr_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941tr.values = true := by
  decide +kernel
theorem c2941t_closed : every (GhostNGram.checkLocal c2941M c2941S 1) c2941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c2941tl c2941tr (by decide +kernel) c2941tl_closed c2941tr_closed
noncomputable def c2941 : VerifiedNonhalting4 := ⟨c2941M,
  GhostNGram.check_neverHalts c2941M c2941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2941t_closed)⟩
noncomputable def c2942M : Machine 4 := unpackMachine4 11279909217
noncomputable def c2942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3038f0e30c83323cc80f10fc43f000c0cf03fc03cd
noncomputable def c2942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3f00fcc3c0cf03cf0f33f3b033cccf3f3
noncomputable def c2942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2942tl c2942tr
noncomputable def c2942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2942t⟩
theorem c2942tl_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tl.values = true := by
  decide +kernel
theorem c2942tr_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942tr.values = true := by
  decide +kernel
theorem c2942t_closed : every (GhostNGram.checkLocal c2942M c2942S 1) c2942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2942tl c2942tr (by decide +kernel) c2942tl_closed c2942tr_closed
noncomputable def c2942 : VerifiedNonhalting4 := ⟨c2942M,
  GhostNGram.check_neverHalts c2942M c2942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2942t_closed)⟩
noncomputable def c2943M : Machine 4 := unpackMachine4 16399909217
noncomputable def c2943tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc0c3f0f0fc3fcf0cf3c0fcf000fc3ccf0033c0ccf00c3c00030303c3c0f0cc3c03cf0
noncomputable def c2943tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ff103fc43ff13cfc433f1ccfc7f3f1003c7fff0cc0c73ff0f3fc03ff03ffc003f1
noncomputable def c2943tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c2943tlll c2943tllr
noncomputable def c2943tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcf3733cd3cf37c3cd00f34c3cd0cf3730cd3fc37ff0d0fc37fff1cc034f00dcfc373ccd
noncomputable def c2943tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300e3003bc00e3fcc83f32cfccbff323c0c8ffcdfff343fcd33f37cfcdcff340f32
noncomputable def c2943tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2943tlrl c2943tlrr
noncomputable def c2943tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2943tll c2943tlr
noncomputable def c2943trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc3b3f0e3fc3bcf0e03c38cf0e0fc38c30e3f03bfc0e0f0380c0e3303bcc0ecf03bc30e
noncomputable def c2943trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f33300cc0f33fff383fce3ff3b00333cf3bfcce0cf383cce3c33bf0ce3f33bf3ce
noncomputable def c2943trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c2943trll c2943trlr
noncomputable def c2943trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf3f300ffc03f33fcc0ff3c3fcfcff330fcc03f3c0fcc0cf3f3ccf00f3c33cfc3f3
noncomputable def c2943trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cffff0ffccfffff3ff3cff3f3fcc3fff33fc0cff333fc30ff303ffc0ffcc3fc3cff
noncomputable def c2943trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249663) c2943trrl c2943trrr
noncomputable def c2943tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c2943trl c2943trr
noncomputable def c2943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c2943tl c2943tr
noncomputable def c2943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c2943t⟩
theorem c2943tlll_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tlll.values = true := by
  decide +kernel
theorem c2943tllr_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tllr.values = true := by
  decide +kernel
theorem c2943tll_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c2943tlll c2943tllr (by decide +kernel) c2943tlll_closed c2943tllr_closed
theorem c2943tlrl_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tlrl.values = true := by
  decide +kernel
theorem c2943tlrr_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tlrr.values = true := by
  decide +kernel
theorem c2943tlr_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2943tlrl c2943tlrr (by decide +kernel) c2943tlrl_closed c2943tlrr_closed
theorem c2943tl_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2943tll c2943tlr (by decide +kernel) c2943tll_closed c2943tlr_closed
theorem c2943trll_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943trll.values = true := by
  decide +kernel
theorem c2943trlr_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943trlr.values = true := by
  decide +kernel
theorem c2943trl_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c2943trll c2943trlr (by decide +kernel) c2943trll_closed c2943trlr_closed
theorem c2943trrl_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943trrl.values = true := by
  decide +kernel
theorem c2943trrr_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943trrr.values = true := by
  decide +kernel
theorem c2943trr_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249663) c2943trrl c2943trrr (by decide +kernel) c2943trrl_closed c2943trrr_closed
theorem c2943tr_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c2943trl c2943trr (by decide +kernel) c2943trl_closed c2943trr_closed
theorem c2943t_closed : every (GhostNGram.checkLocal c2943M c2943S 2) c2943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c2943tl c2943tr (by decide +kernel) c2943tl_closed c2943tr_closed
noncomputable def c2943 : VerifiedNonhalting4 := ⟨c2943M,
  GhostNGram.check_neverHalts c2943M c2943S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2943t_closed)⟩
noncomputable def c2944M : Machine 4 := unpackMachine4 17679909217
noncomputable def c2944tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cdcffc000f103fc403f0000c030f0cc3c03ff0
noncomputable def c2944tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ecfccb33f2cffc80f3203f34cfcdcc0c83f32
noncomputable def c2944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2944tll c2944tlr
noncomputable def c2944trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033ccf383fcecff3b3cce0fc3b3f0ecc33833ce
noncomputable def c2944trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff033fcccff30ffccf3f30fcccff3300fcc0ff
noncomputable def c2944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c2944trl c2944trr
noncomputable def c2944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c2944tl c2944tr
noncomputable def c2944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2944t⟩
theorem c2944tll_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944tll.values = true := by
  decide +kernel
theorem c2944tlr_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944tlr.values = true := by
  decide +kernel
theorem c2944tl_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2944tll c2944tlr (by decide +kernel) c2944tll_closed c2944tlr_closed
theorem c2944trl_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944trl.values = true := by
  decide +kernel
theorem c2944trr_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944trr.values = true := by
  decide +kernel
theorem c2944tr_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c2944trl c2944trr (by decide +kernel) c2944trl_closed c2944trr_closed
theorem c2944t_closed : every (GhostNGram.checkLocal c2944M c2944S 2) c2944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c2944tl c2944tr (by decide +kernel) c2944tl_closed c2944tr_closed
noncomputable def c2944 : VerifiedNonhalting4 := ⟨c2944M,
  GhostNGram.check_neverHalts c2944M c2944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2944t_closed)⟩
noncomputable def c2945M : Machine 4 := unpackMachine4 21519909217
noncomputable def c2945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c383cd0cc8c0e3fc00f100c0cf00fc03f1
noncomputable def c2945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fccff0ff03cf0f33f3b033cccf3f3
noncomputable def c2945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2945tl c2945tr
noncomputable def c2945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2945t⟩
theorem c2945tl_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tl.values = true := by
  decide +kernel
theorem c2945tr_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945tr.values = true := by
  decide +kernel
theorem c2945t_closed : every (GhostNGram.checkLocal c2945M c2945S 1) c2945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2945tl c2945tr (by decide +kernel) c2945tl_closed c2945tr_closed
noncomputable def c2945 : VerifiedNonhalting4 := ⟨c2945M,
  GhostNGram.check_neverHalts c2945M c2945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2945t_closed)⟩
noncomputable def c2946M : Machine 4 := unpackMachine4 22799909217
noncomputable def c2946tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7ff003c43f000c0cf0f3c0ff0
noncomputable def c2946tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303bfcd0cc83cd0fc4ff1ffc4fcd
noncomputable def c2946tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2946tll c2946tlr
noncomputable def c2946trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ccfceff38cce0c38f0efc3bcce
noncomputable def c2946trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ff3f303cf0f30fcf03f
noncomputable def c2946tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2946trl c2946trr
noncomputable def c2946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2946tl c2946tr
noncomputable def c2946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2946t⟩
theorem c2946tll_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tll.values = true := by
  decide +kernel
theorem c2946tlr_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tlr.values = true := by
  decide +kernel
theorem c2946tl_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2946tll c2946tlr (by decide +kernel) c2946tll_closed c2946tlr_closed
theorem c2946trl_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946trl.values = true := by
  decide +kernel
theorem c2946trr_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946trr.values = true := by
  decide +kernel
theorem c2946tr_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2946trl c2946trr (by decide +kernel) c2946trl_closed c2946trr_closed
theorem c2946t_closed : every (GhostNGram.checkLocal c2946M c2946S 1) c2946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2946tl c2946tr (by decide +kernel) c2946tl_closed c2946tr_closed
noncomputable def c2946 : VerifiedNonhalting4 := ⟨c2946M,
  GhostNGram.check_neverHalts c2946M c2946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2946t_closed)⟩
noncomputable def c2947M : Machine 4 := unpackMachine4 24079909217
noncomputable def c2947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e3c383f20cc8cf23fc80f10fc43f000c0cf03fc03cd
noncomputable def c2947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3ffc0ff33fc3ff0f30fcf3333f3b03303cf3f3
noncomputable def c2947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c2947tl c2947tr
noncomputable def c2947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2947t⟩
theorem c2947tl_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tl.values = true := by
  decide +kernel
theorem c2947tr_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947tr.values = true := by
  decide +kernel
theorem c2947t_closed : every (GhostNGram.checkLocal c2947M c2947S 1) c2947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c2947tl c2947tr (by decide +kernel) c2947tl_closed c2947tr_closed
noncomputable def c2947 : VerifiedNonhalting4 := ⟨c2947M,
  GhostNGram.check_neverHalts c2947M c2947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2947t_closed)⟩
noncomputable def c2948M : Machine 4 := unpackMachine4 3597037217
noncomputable def c2948tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaab01358b1558a04d593556280039990000c48ca040000135615559c04d62c6c598009aa88aac0000a04000558918000000000602c530000180000a0026aa00000003281
noncomputable def c2948tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d150000b2701549ab2c9e2ab26ac71700009ab120caab26ac71774540002c9d56880095560154000120c002d58950e000a000143ac59800050eb3a20025558b350000483
noncomputable def c2948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1469549904642) c2948tl c2948tr
noncomputable def c2948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1354d5956240048000), (unpackWindows 12 3 5 0x8aac555ac59aad1b3a2ab3ad153a2a0154ab140028000), c2948t⟩
theorem c2948tl_closed : every (GhostNGram.checkLocal c2948M c2948S 2) c2948tl.values = true := by
  decide +kernel
theorem c2948tr_closed : every (GhostNGram.checkLocal c2948M c2948S 2) c2948tr.values = true := by
  decide +kernel
theorem c2948t_closed : every (GhostNGram.checkLocal c2948M c2948S 2) c2948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1469549904642) c2948tl c2948tr (by decide +kernel) c2948tl_closed c2948tr_closed
noncomputable def c2948 : VerifiedNonhalting4 := ⟨c2948M,
  GhostNGram.check_neverHalts c2948M c2948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2948t_closed)⟩
noncomputable def c2949M : Machine 4 := unpackMachine4 3597197217
noncomputable def c2949tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1316157aa40000a0400000032810000c48ca04c530000281000000006000004589180000a00262a24530000281
noncomputable def c2949tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55262c9270154000120c000262c48393d4000249c002c58950e298a0000c095228000302000a00014395278009546
noncomputable def c2949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732561610673) c2949tl c2949tr
noncomputable def c2949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1314c5916240048000), (unpackWindows 11 3 5 0xf548aa92a4f93d402aa45318a6548a53140028000), c2949t⟩
theorem c2949tl_closed : every (GhostNGram.checkLocal c2949M c2949S 2) c2949tl.values = true := by
  decide +kernel
theorem c2949tr_closed : every (GhostNGram.checkLocal c2949M c2949S 2) c2949tr.values = true := by
  decide +kernel
theorem c2949t_closed : every (GhostNGram.checkLocal c2949M c2949S 2) c2949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732561610673) c2949tl c2949tr (by decide +kernel) c2949tl_closed c2949tr_closed
noncomputable def c2949 : VerifiedNonhalting4 := ⟨c2949M,
  GhostNGram.check_neverHalts c2949M c2949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2949t_closed)⟩
noncomputable def c2950M : Machine 4 := unpackMachine4 3597357217
noncomputable def c2950tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x152280003020000c48ca0400001316152aa404c5ec5ea90000281000000006000004589180000a00262a00000003281
noncomputable def c2950tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55262c9270154000120c000262c48393d4000249c002c58950e298c0000c08c630000302000a00014395278009546
noncomputable def c2950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2496181306114) c2950tl c2950tr
noncomputable def c2950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1314c5916240048000), (unpackWindows 11 3 5 0xf548aa92a4f93d402a8c6314c6914ca9140028000), c2950t⟩
theorem c2950tl_closed : every (GhostNGram.checkLocal c2950M c2950S 2) c2950tl.values = true := by
  decide +kernel
theorem c2950tr_closed : every (GhostNGram.checkLocal c2950M c2950S 2) c2950tr.values = true := by
  decide +kernel
theorem c2950t_closed : every (GhostNGram.checkLocal c2950M c2950S 2) c2950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2496181306114) c2950tl c2950tr (by decide +kernel) c2950tl_closed c2950tr_closed
noncomputable def c2950 : VerifiedNonhalting4 := ⟨c2950M,
  GhostNGram.check_neverHalts c2950M c2950S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2950t_closed)⟩
noncomputable def c2951M : Machine 4 := unpackMachine4 3597517217
noncomputable def c2951tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca04002cd979a8551f365e6a1eaa0000281000a00266a0002c5979a8000000006000004d89180550a0026261547c5979a8
noncomputable def c2951tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2aa8cbcd8f5eaa01337b12aa8cbcdec5eaa32f37b10000cbcd855eaa01317b12aa804c5855eaa0131615000004cd854aaa01337b1
noncomputable def c2951tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51524225) c2951tll c2951tlr
noncomputable def c2951trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x99b120d547cd9754ea14c000120c0550000483551e0025519547800954e550a0000c08002800050e000b3625439547c59754e
noncomputable def c2951trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa3d579b297e8f55e6cbd3a3d498b297e8f5266ca5f015498b2f4e8f5262cbd3a3d4000289c055266ca27015579b289c0555e6cbd3
noncomputable def c2951tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99009667) c2951trl c2951trr
noncomputable def c2951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107271755325) c2951tl c2951tr
noncomputable def c2951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1365e2cbb2f3026604c6f36266c4c5936240048000), (unpackWindows 8 3 5 0x7aa85551547d1ea0154aa140028000), c2951t⟩
theorem c2951tll_closed : every (GhostNGram.checkLocal c2951M c2951S 2) c2951tll.values = true := by
  decide +kernel
theorem c2951tlr_closed : every (GhostNGram.checkLocal c2951M c2951S 2) c2951tlr.values = true := by
  decide +kernel
theorem c2951tl_closed : every (GhostNGram.checkLocal c2951M c2951S 2) c2951tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51524225) c2951tll c2951tlr (by decide +kernel) c2951tll_closed c2951tlr_closed
theorem c2951trl_closed : every (GhostNGram.checkLocal c2951M c2951S 2) c2951trl.values = true := by
  decide +kernel
theorem c2951trr_closed : every (GhostNGram.checkLocal c2951M c2951S 2) c2951trr.values = true := by
  decide +kernel
theorem c2951tr_closed : every (GhostNGram.checkLocal c2951M c2951S 2) c2951tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99009667) c2951trl c2951trr (by decide +kernel) c2951trl_closed c2951trr_closed
theorem c2951t_closed : every (GhostNGram.checkLocal c2951M c2951S 2) c2951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107271755325) c2951tl c2951tr (by decide +kernel) c2951tl_closed c2951tr_closed
noncomputable def c2951 : VerifiedNonhalting4 := ⟨c2951M,
  GhostNGram.check_neverHalts c2951M c2951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2951t_closed)⟩
noncomputable def c2952M : Machine 4 := unpackMachine4 3597997217
noncomputable def c2952tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040003123281000b365e6a1547cd979a87aa80000a0554799979a8000b065e6a000280099a8000000006000004d89180000a665e6a1547c1979a8
noncomputable def c2952tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7aa800418f4aaa32f363d2aa8cbcdec5eaa32f37b12aa800418f5eaa00107b12aa804cdec400032f36157aa8001985400001336157aa80019ec5eaa01337b1
noncomputable def c2952tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732828821013) c2952tll c2952tlr
noncomputable def c2952trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x99b120c0005e6c483551f065d539547cd9754e0154000120d5478000842551e0025538002cd8950e550a0000c08002800050e551e0002069547999754e
noncomputable def c2952trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa3d499b297e8f55e6ca5fa3d579b2f4e8f500cca5fa3d4083297c055020cbd3a3d40832f4c05500ccbd3015499b289c0555e6ca27a3d40332f4c0555e6cbd3
noncomputable def c2952tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2814545758759) c2952trl c2952trr
noncomputable def c2952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2107271755325) c2952tl c2952tr
noncomputable def c2952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x26cbc197332ecbcc0998010bcd899b010600cc9b1200240030000), (unpackWindows 7 3 5 0xf550aaa2a8fa3d402a80028000), c2952t⟩
theorem c2952tll_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952tll.values = true := by
  decide +kernel
theorem c2952tlr_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952tlr.values = true := by
  decide +kernel
theorem c2952tl_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732828821013) c2952tll c2952tlr (by decide +kernel) c2952tll_closed c2952tlr_closed
theorem c2952trl_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952trl.values = true := by
  decide +kernel
theorem c2952trr_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952trr.values = true := by
  decide +kernel
theorem c2952tr_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2814545758759) c2952trl c2952trr (by decide +kernel) c2952trl_closed c2952trr_closed
theorem c2952t_closed : every (GhostNGram.checkLocal c2952M c2952S 2) c2952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2107271755325) c2952tl c2952tr (by decide +kernel) c2952tl_closed c2952tr_closed
noncomputable def c2952 : VerifiedNonhalting4 := ⟨c2952M,
  GhostNGram.check_neverHalts c2952M c2952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2952t_closed)⟩
noncomputable def c2953M : Machine 4 := unpackMachine4 3598157217
noncomputable def c2953tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15950275cd9015409d7366d150275cd9000004d585400000032810000c48ca04aab01358b18aac0000a062ab0013ab8caac004eae00028009aa80000000060000055891802aac004eae32ab0000281
noncomputable def c2953tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x15950000b4fb4540002c9c05526acb2700009ab120f2ac80135560154000120d567000099b2ab2004d55b2ab000671655a20025558aab0006716000a0001438002d58950e8aac0019c5a2ac8013556
noncomputable def c2953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1469549904642) c2953tl c2953tr
noncomputable def c2953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x9a80134d5956240048000), (unpackWindows 12 3 5 0xcab31564aace5568aac5559568ab2ab45402a80028000), c2953t⟩
theorem c2953tl_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953tl.values = true := by
  decide +kernel
theorem c2953tr_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953tr.values = true := by
  decide +kernel
theorem c2953t_closed : every (GhostNGram.checkLocal c2953M c2953S 2) c2953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1469549904642) c2953tl c2953tr (by decide +kernel) c2953tl_closed c2953tr_closed
noncomputable def c2953 : VerifiedNonhalting4 := ⟨c2953M,
  GhostNGram.check_neverHalts c2953M c2953S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2953t_closed)⟩
noncomputable def c2954M : Machine 4 := unpackMachine4 3598317217
noncomputable def c2954tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1562800030273a60000c095670000999739c0002666ce700009992aac04d62c400000032810000c48ca040028009aa80000000060000055891808aac0000a040000135615
noncomputable def c2954tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb39c0019d3d567000674fb4540002c9c05526acb27739c0019d3c00026ac4832aac0019c5d5688009556000a0001438002d58950e0154000120e2ab0006717
noncomputable def c2954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3086336656130) c2954tl c2954tr
noncomputable def c2954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1354d5956240048000), (unpackWindows 10 3 5 0x22ab155655a2ab3ace739ceb45402a80028000), c2954t⟩
theorem c2954tl_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tl.values = true := by
  decide +kernel
theorem c2954tr_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954tr.values = true := by
  decide +kernel
theorem c2954t_closed : every (GhostNGram.checkLocal c2954M c2954S 2) c2954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3086336656130) c2954tl c2954tr (by decide +kernel) c2954tl_closed c2954tr_closed
noncomputable def c2954 : VerifiedNonhalting4 := ⟨c2954M,
  GhostNGram.check_neverHalts c2954M c2954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2954t_closed)⟩
noncomputable def c2955M : Machine 4 := unpackMachine4 3598637217
noncomputable def c2955tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ab00000a0400000032812dd55677782375559dde0bdd556777830e88009aa8015556777800005589180000000006030538000180000a0026aa3115559dde0
noncomputable def c2955tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xbab004d62c558701356458deeceeeea6f7bb3bbba92ab004d62c405bb3bbba9c46eceeeea4002b3bbba9000004d5855582800391d5622ceeeea4b7bb3bbba9
noncomputable def c2955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51524225) c2955tll c2955tlr
noncomputable def c2955trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x154000120dd1500004832def56755ba37bd59d56ebdef56755b95888009556016f56755bb0e8800050e560a0000e08002800050e000b562543b11bd59d56e
noncomputable def c2955trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x237526acc77bdd49ab31de2ac26acebbbab09ab3aecb7526acc77c454000309c05526acc272ab001c9c5e2ac0072717bab001c9c5caac26acebb
noncomputable def c2955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40551555) c2955trl c2955trr
noncomputable def c2955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1479347812553) c2955tl c2955tr
noncomputable def c2955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1567409aa6acab1200240018000), (unpackWindows 19 3 5 0x175622ac1558bdef1bdcb7be237016eac470e8ab0ebdd51ba8b75622a0154ac140028000), c2955t⟩
theorem c2955tll_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955tll.values = true := by
  decide +kernel
theorem c2955tlr_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955tlr.values = true := by
  decide +kernel
theorem c2955tl_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51524225) c2955tll c2955tlr (by decide +kernel) c2955tll_closed c2955tlr_closed
theorem c2955trl_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955trl.values = true := by
  decide +kernel
theorem c2955trr_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955trr.values = true := by
  decide +kernel
theorem c2955tr_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40551555) c2955trl c2955trr (by decide +kernel) c2955trl_closed c2955trr_closed
theorem c2955t_closed : every (GhostNGram.checkLocal c2955M c2955S 2) c2955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1479347812553) c2955tl c2955tr (by decide +kernel) c2955tl_closed c2955tr_closed
noncomputable def c2955 : VerifiedNonhalting4 := ⟨c2955M,
  GhostNGram.check_neverHalts c2955M c2955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2955t_closed)⟩
noncomputable def c2956M : Machine 4 := unpackMachine4 3598797217
noncomputable def c2956tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1316157aa40000a0400000032810000c48ca04e538000281000000006000004589180000a00262a24538000281
noncomputable def c2956tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55262c9270154000120c000262c48393d4000249c002c58950e29ca0000e095228000382000a00014395278009546
noncomputable def c2956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732561610673) c2956tl c2956tr
noncomputable def c2956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1314c5916240048000), (unpackWindows 11 3 5 0xf548aa92a4f93d402aa4539ca7548a53940028000), c2956t⟩
theorem c2956tl_closed : every (GhostNGram.checkLocal c2956M c2956S 2) c2956tl.values = true := by
  decide +kernel
theorem c2956tr_closed : every (GhostNGram.checkLocal c2956M c2956S 2) c2956tr.values = true := by
  decide +kernel
theorem c2956t_closed : every (GhostNGram.checkLocal c2956M c2956S 2) c2956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732561610673) c2956tl c2956tr (by decide +kernel) c2956tl_closed c2956tr_closed
noncomputable def c2956 : VerifiedNonhalting4 := ⟨c2956M,
  GhostNGram.check_neverHalts c2956M c2956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2956t_closed)⟩
noncomputable def c2957M : Machine 4 := unpackMachine4 3598957217
noncomputable def c2957tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x152280003820000c48ca0400001316152aa404c5ec5ea90000281000000006000004589180000a00262a00000003281
noncomputable def c2957tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55262c9270154000120c000262c48393d4000249c002c58950e29ce0000e08e738000382000a00014395278009546
noncomputable def c2957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2496315523970) c2957tl c2957tr
noncomputable def c2957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1314c5916240048000), (unpackWindows 11 3 5 0xf548aa92a4f93d402a8e7394e7914ea9140028000), c2957t⟩
theorem c2957tl_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tl.values = true := by
  decide +kernel
theorem c2957tr_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957tr.values = true := by
  decide +kernel
theorem c2957t_closed : every (GhostNGram.checkLocal c2957M c2957S 2) c2957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2496315523970) c2957tl c2957tr (by decide +kernel) c2957tl_closed c2957tr_closed
noncomputable def c2957 : VerifiedNonhalting4 := ⟨c2957M,
  GhostNGram.check_neverHalts c2957M c2957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2957t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part170
