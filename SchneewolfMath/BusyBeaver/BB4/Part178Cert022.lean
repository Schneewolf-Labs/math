import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c1929M : Machine 4 := unpackMachine4 3308933257
noncomputable def c1929tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303f7c0fd03fc40fcc003c7c03d3ffc0f3f003fc0f0f0000c3f0300cfc033cc
noncomputable def c1929tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3cf0330cff83ffe3c33fcffd0fff433fd00ff7c3fd03ff4303e
noncomputable def c1929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1929tl c1929tr
noncomputable def c1929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1929t⟩
theorem c1929tl_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tl.values = true := by
  decide +kernel
theorem c1929tr_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929tr.values = true := by
  decide +kernel
theorem c1929t_closed : every (GhostNGram.checkLocal c1929M c1929S 2) c1929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1929tl c1929tr (by decide +kernel) c1929tl_closed c1929tr_closed
noncomputable def c1929 : VerifiedNonhalting4 := ⟨c1929M,
  GhostNGram.check_neverHalts c1929M c1929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1929t_closed)⟩
noncomputable def c1930M : Machine 4 := unpackMachine4 4588933257
noncomputable def c1930tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xba6001d6490a980075924826001d64900003d6d18000000000600a938000180824e00006000028075924
noncomputable def c1930tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4c12000ea740000deb6950152000ea7400000032812a6001bd722098006f5c8ba6001bd7200002da3281
noncomputable def c1930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671544776) c1930tll c1930tlr
noncomputable def c1930trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaf5b523a098000048eba60000123930900037d54c1237aef053748debbc10164000df54002800048e
noncomputable def c1930trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4dd2000e0fc0548deb8374c12000e0fc05480003832a6e01bd2ba09b806f4aeba6e01bd2b93048000383
noncomputable def c1930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727997412526) c1930trl c1930trr
noncomputable def c1930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22697393089) c1930tl c1930tr
noncomputable def c1930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x6f7ada37ac0018000), (unpackWindows 11 3 5 0x174de09b9537ba6104c0a9826e94c1202a40028000), c1930t⟩
theorem c1930tll_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tll.values = true := by
  decide +kernel
theorem c1930tlr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tlr.values = true := by
  decide +kernel
theorem c1930tl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671544776) c1930tll c1930tlr (by decide +kernel) c1930tll_closed c1930tlr_closed
theorem c1930trl_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930trl.values = true := by
  decide +kernel
theorem c1930trr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930trr.values = true := by
  decide +kernel
theorem c1930tr_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727997412526) c1930trl c1930trr (by decide +kernel) c1930trl_closed c1930trr_closed
theorem c1930t_closed : every (GhostNGram.checkLocal c1930M c1930S 2) c1930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22697393089) c1930tl c1930tr (by decide +kernel) c1930tl_closed c1930tr_closed
noncomputable def c1930 : VerifiedNonhalting4 := ⟨c1930M,
  GhostNGram.check_neverHalts c1930M c1930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1930t_closed)⟩
noncomputable def c1931M : Machine 4 := unpackMachine4 5868933257
noncomputable def c1931tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33ff00f333cc0fc33f000c0c30f0c0ff0
noncomputable def c1931tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c1931tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1931tll c1931tlr
noncomputable def c1931trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccffefff803330f8cfecff4ffdfff7cfe
noncomputable def c1931trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cfcf3c0cf003f00ff03f0cf
noncomputable def c1931tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1931trl c1931trr
noncomputable def c1931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1931tl c1931tr
noncomputable def c1931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1931t⟩
theorem c1931tll_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tll.values = true := by
  decide +kernel
theorem c1931tlr_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tlr.values = true := by
  decide +kernel
theorem c1931tl_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1931tll c1931tlr (by decide +kernel) c1931tll_closed c1931tlr_closed
theorem c1931trl_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931trl.values = true := by
  decide +kernel
theorem c1931trr_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931trr.values = true := by
  decide +kernel
theorem c1931tr_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1931trl c1931trr (by decide +kernel) c1931trl_closed c1931trr_closed
theorem c1931t_closed : every (GhostNGram.checkLocal c1931M c1931S 1) c1931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1931tl c1931tr (by decide +kernel) c1931tl_closed c1931tr_closed
noncomputable def c1931 : VerifiedNonhalting4 := ⟨c1931M,
  GhostNGram.check_neverHalts c1931M c1931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1931t_closed)⟩
noncomputable def c1932M : Machine 4 := unpackMachine4 8428933257
noncomputable def c1932tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xbcaef5c24900028075924000af5c2490b2bb570924bcaed5c2490b2bbd70924bcae01c24900003d6d1802cae01c2492e93800018000000000600a9380001800000d5b4600002b570924
noncomputable def c1932tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb6ada540000deb6950000000ca04b2b806f5c8bcae01bd7200002da3281bcaef5b5720002bd6d5c82caef5b5720b2bb56d5c8bcae01d6490002b56d5c8bcaed5b5720002806f5c8
noncomputable def c1932tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 767591668004) c1932tll c1932tlr
noncomputable def c1932trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa000123af2b800048e016437adb740592dab6dd95e4b6adb765790deb6dd0164000df540590debbc195e437aef040592dabbc195d2000ea765790003bc195e4b6aef0657900037d5
noncomputable def c1932trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x95d237ae0de574800383f95d2b6ae0de57480003830152b6ae0dc0548deb837bcae01bd2baf2bbd6d4ae2cae01bd2baf2bb56d4ae000af5b5238b2bb56d4ae2caef5b52b80548000383
noncomputable def c1932tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727110798) c1932trl c1932trr
noncomputable def c1932t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682811037) c1932tl c1932tr
noncomputable def c1932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1bdeb6b56d1bd6b6ac0018000), (unpackWindows 8 3 5 0xbcae595e57900b295d202a40028000), c1932t⟩
theorem c1932tll_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tll.values = true := by
  decide +kernel
theorem c1932tlr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tlr.values = true := by
  decide +kernel
theorem c1932tl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 767591668004) c1932tll c1932tlr (by decide +kernel) c1932tll_closed c1932tlr_closed
theorem c1932trl_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trl.values = true := by
  decide +kernel
theorem c1932trr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932trr.values = true := by
  decide +kernel
theorem c1932tr_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727110798) c1932trl c1932trr (by decide +kernel) c1932trl_closed c1932trr_closed
theorem c1932t_closed : every (GhostNGram.checkLocal c1932M c1932S 2) c1932t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682811037) c1932tl c1932tr (by decide +kernel) c1932tl_closed c1932tr_closed
noncomputable def c1932 : VerifiedNonhalting4 := ⟨c1932M,
  GhostNGram.check_neverHalts c1932M c1932S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1932t_closed)⟩
noncomputable def c1933M : Machine 4 := unpackMachine4 9708933257
noncomputable def c1933tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc3fff0fcfc3fcf00cfc00ff0fc3c3ff30003c3fc30000c3f030fccc00cf0
noncomputable def c1933tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333d03cf43c3d0c0f40c3d00cf403f103fc43fcc0333033cc003c4003d
noncomputable def c1933tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c1933tll c1933tlr
noncomputable def c1933trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fe0f3f8303e33ff4fffd0f0f8c3fd3cff4ccfd303f4f0fd3f3f40ffd
noncomputable def c1933trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3cf0cf3cc3cff0f3f33cff333c03cfc330fff8f0333ccccfc0f
noncomputable def c1933tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1933trl c1933trr
noncomputable def c1933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16189) c1933tl c1933tr
noncomputable def c1933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1933t⟩
theorem c1933tll_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tll.values = true := by
  decide +kernel
theorem c1933tlr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tlr.values = true := by
  decide +kernel
theorem c1933tl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c1933tll c1933tlr (by decide +kernel) c1933tll_closed c1933tlr_closed
theorem c1933trl_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trl.values = true := by
  decide +kernel
theorem c1933trr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933trr.values = true := by
  decide +kernel
theorem c1933tr_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1933trl c1933trr (by decide +kernel) c1933trl_closed c1933trr_closed
theorem c1933t_closed : every (GhostNGram.checkLocal c1933M c1933S 2) c1933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16189) c1933tl c1933tr (by decide +kernel) c1933tl_closed c1933tr_closed
noncomputable def c1933 : VerifiedNonhalting4 := ⟨c1933M,
  GhostNGram.check_neverHalts c1933M c1933S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1933t_closed)⟩
noncomputable def c1934M : Machine 4 := unpackMachine4 10988933257
noncomputable def c1934tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x156000f2740000e2d7950000d8b5e540000003281000b16c5b40002c5b9a5c0000d78ca04b7dc5b1434000a01e68b0b7d80714342df601c5a8000000001802ace000060000045af1802df716c5a8000280716d0
noncomputable def c1934tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5bb62ddcb0156d8b64fc05b8e2ddcb01560000e0c002c5af58e000b16caeb80558e2d93f016ed8b73b405a362d8e5016e38b73b405a00038e5bed038b6316fb4362d8c5016838b6394002800058e
noncomputable def c1934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3278133803205) c1934tl c1934tr
noncomputable def c1934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x116c4038c5af6c5a38b40018000), (unpackWindows 5 3 5 0x16fb016e02ac0028000), c1934t⟩
theorem c1934tl_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tl.values = true := by
  decide +kernel
theorem c1934tr_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934tr.values = true := by
  decide +kernel
theorem c1934t_closed : every (GhostNGram.checkLocal c1934M c1934S 2) c1934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3278133803205) c1934tl c1934tr (by decide +kernel) c1934tl_closed c1934tr_closed
noncomputable def c1934 : VerifiedNonhalting4 := ⟨c1934M,
  GhostNGram.check_neverHalts c1934M c1934S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1934t_closed)⟩
noncomputable def c1935M : Machine 4 := unpackMachine4 12268933257
noncomputable def c1935tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00cfc3ff30fc3c3fcf00f0c3fc30000c03030fc0c3f330
noncomputable def c1935tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f40ff1003f4c0fd0cf303fcc03fc03ff0fffc000f1
noncomputable def c1935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c1935tll c1935tlr
noncomputable def c1935trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffe000cc303e0f0f833fe03ff4cffd3f3f4c3fd3cff4fffd
noncomputable def c1935trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3cf0cf3f33cf3cf0303c330f3f0ccf3333fccc3f0f
noncomputable def c1935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c1935trl c1935trr
noncomputable def c1935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1935tl c1935tr
noncomputable def c1935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1935t⟩
theorem c1935tll_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tll.values = true := by
  decide +kernel
theorem c1935tlr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tlr.values = true := by
  decide +kernel
theorem c1935tl_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c1935tll c1935tlr (by decide +kernel) c1935tll_closed c1935tlr_closed
theorem c1935trl_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935trl.values = true := by
  decide +kernel
theorem c1935trr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935trr.values = true := by
  decide +kernel
theorem c1935tr_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c1935trl c1935trr (by decide +kernel) c1935trl_closed c1935trr_closed
theorem c1935t_closed : every (GhostNGram.checkLocal c1935M c1935S 2) c1935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1935tl c1935tr (by decide +kernel) c1935tl_closed c1935tr_closed
noncomputable def c1935 : VerifiedNonhalting4 := ⟨c1935M,
  GhostNGram.check_neverHalts c1935M c1935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1935t_closed)⟩
noncomputable def c1936M : Machine 4 := unpackMachine4 14828933257
noncomputable def c1936tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xd78ca040000e2d795000b16c5b40ab9c5b1434000a01c5b400000003281000b16e68b0ab9c5b16a0000a01de8b000045af18000000000600ab380001802ae601c5a80ab98071434
noncomputable def c1936tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x15638b66fc055b62d9bf000b16bd63805a362d8e5000a000163805580003830168000e3740558e2dccd0156d8b73357340e2d8c50156000ee7573400038c55cd0d8b631405a0e2d8e5
noncomputable def c1936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56809365) c1936tl c1936tr
noncomputable def c1936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x116c4038c5af6c5a38b40018000), (unpackWindows 4 3 5 0x2ae602ac0028000), c1936t⟩
theorem c1936tl_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tl.values = true := by
  decide +kernel
theorem c1936tr_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936tr.values = true := by
  decide +kernel
theorem c1936t_closed : every (GhostNGram.checkLocal c1936M c1936S 2) c1936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56809365) c1936tl c1936tr (by decide +kernel) c1936tl_closed c1936tr_closed
noncomputable def c1936 : VerifiedNonhalting4 := ⟨c1936M,
  GhostNGram.check_neverHalts c1936M c1936S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1936t_closed)⟩
noncomputable def c1937M : Machine 4 := unpackMachine4 16108933257
noncomputable def c1937tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3300ff03ffc033f0000c3f0303c3c0f3f0
noncomputable def c1937tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f7c03dfc0f400f13cf300fcc3ff300ff1
noncomputable def c1937tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1937tll c1937tlr
noncomputable def c1937trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ff7f3fd03ff7c3fd3c3f7f0fd00ff433fd
noncomputable def c1937trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf0ff3cffc3ffeffff4303e0cff8f033
noncomputable def c1937tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1937trl c1937trr
noncomputable def c1937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c1937tl c1937tr
noncomputable def c1937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1937t⟩
theorem c1937tll_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tll.values = true := by
  decide +kernel
theorem c1937tlr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tlr.values = true := by
  decide +kernel
theorem c1937tl_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1937tll c1937tlr (by decide +kernel) c1937tll_closed c1937tlr_closed
theorem c1937trl_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937trl.values = true := by
  decide +kernel
theorem c1937trr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937trr.values = true := by
  decide +kernel
theorem c1937tr_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1937trl c1937trr (by decide +kernel) c1937trl_closed c1937trr_closed
theorem c1937t_closed : every (GhostNGram.checkLocal c1937M c1937S 2) c1937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c1937tl c1937tr (by decide +kernel) c1937tl_closed c1937tr_closed
noncomputable def c1937 : VerifiedNonhalting4 := ⟨c1937M,
  GhostNGram.check_neverHalts c1937M c1937S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1937t_closed)⟩
noncomputable def c1938M : Machine 4 := unpackMachine4 17388933257
noncomputable def c1938tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2298bd77924000a01bd7222988075924000af5de490a98bd779240000f5b4600002807592400000000600a9380001808a4e0000600a988075924
noncomputable def c1938tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13148003a9d015237aef140000deb6950000b7ada540548003a9d8a62f5bd72000000032818a6201bd720002bd6f5c82a62f5bd7200002da3281
noncomputable def c1938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728131630536) c1938tll c1938tlr
noncomputable def c1938trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2298800048e000af5b52380592deb7dd4c64b7adf74002800048e4c64000df540590deb7dd0152b7aef15314adebbc50164000df553190deb7dd
noncomputable def c1938trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4c52b7ae2fc054adeb8b74c52000e2fd3148deb8bf01520000e0d31480003838a6201bd2b8a98bd6f4ae8a62f5bd2b80548deb8b7
noncomputable def c1938tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728131630254) c1938trl c1938trr
noncomputable def c1938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311187581893) c1938tl c1938tr
noncomputable def c1938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf5bc037bd6d5bd637ac0018000), (unpackWindows 6 3 5 0x229895314c5202a40028000), c1938t⟩
theorem c1938tll_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tll.values = true := by
  decide +kernel
theorem c1938tlr_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tlr.values = true := by
  decide +kernel
theorem c1938tl_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728131630536) c1938tll c1938tlr (by decide +kernel) c1938tll_closed c1938tlr_closed
theorem c1938trl_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938trl.values = true := by
  decide +kernel
theorem c1938trr_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938trr.values = true := by
  decide +kernel
theorem c1938tr_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728131630254) c1938trl c1938trr (by decide +kernel) c1938trl_closed c1938trr_closed
theorem c1938t_closed : every (GhostNGram.checkLocal c1938M c1938S 2) c1938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311187581893) c1938tl c1938tr (by decide +kernel) c1938tl_closed c1938tr_closed
noncomputable def c1938 : VerifiedNonhalting4 := ⟨c1938M,
  GhostNGram.check_neverHalts c1938M c1938S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1938t_closed)⟩
noncomputable def c1939M : Machine 4 := unpackMachine4 18668933257
noncomputable def c1939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdff300f10fc7ff00f303f000c3c303fc0fcc
noncomputable def c1939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ffbc33f0ffffd30fb3fdf3f43fd3ff4cfe
noncomputable def c1939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1939tl c1939tr
noncomputable def c1939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1939t⟩
theorem c1939tl_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tl.values = true := by
  decide +kernel
theorem c1939tr_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939tr.values = true := by
  decide +kernel
theorem c1939t_closed : every (GhostNGram.checkLocal c1939M c1939S 1) c1939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1939tl c1939tr (by decide +kernel) c1939tl_closed c1939tr_closed
noncomputable def c1939 : VerifiedNonhalting4 := ⟨c1939M,
  GhostNGram.check_neverHalts c1939M c1939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1939t_closed)⟩
noncomputable def c1940M : Machine 4 := unpackMachine4 21228933257
noncomputable def c1940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303d03c43f13f33ccc0f33fccffc03f03fc0cf000c3c30f3c0ccc
noncomputable def c1940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0cccfe3ffbc3ffff73fd3ff7cfdc3f4cfd0ff4c3e
noncomputable def c1940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1940tl c1940tr
noncomputable def c1940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1940t⟩
theorem c1940tl_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tl.values = true := by
  decide +kernel
theorem c1940tr_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940tr.values = true := by
  decide +kernel
theorem c1940t_closed : every (GhostNGram.checkLocal c1940M c1940S 1) c1940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1940tl c1940tr (by decide +kernel) c1940tl_closed c1940tr_closed
noncomputable def c1940 : VerifiedNonhalting4 := ⟨c1940M,
  GhostNGram.check_neverHalts c1940M c1940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1940t_closed)⟩
noncomputable def c1941M : Machine 4 := unpackMachine4 22508933257
noncomputable def c1941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdff300f10fc7ff00f303f000c3c303fc0fcc
noncomputable def c1941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ffbc33f0ffffd30fb3fdf3f43fd3ff4cfe
noncomputable def c1941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1941tl c1941tr
noncomputable def c1941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1941t⟩
theorem c1941tl_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tl.values = true := by
  decide +kernel
theorem c1941tr_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941tr.values = true := by
  decide +kernel
theorem c1941t_closed : every (GhostNGram.checkLocal c1941M c1941S 1) c1941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1941tl c1941tr (by decide +kernel) c1941tl_closed c1941tr_closed
noncomputable def c1941 : VerifiedNonhalting4 := ⟨c1941M,
  GhostNGram.check_neverHalts c1941M c1941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1941t_closed)⟩
noncomputable def c1942M : Machine 4 := unpackMachine4 23788933257
noncomputable def c1942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd33f43f1ff300f103f7ff00f303f000c3c303fc0fcc
noncomputable def c1942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc333ffbffef0fcc3e33f8ffd0ff73fdfff7cfe
noncomputable def c1942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1942tl c1942tr
noncomputable def c1942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1942t⟩
theorem c1942tl_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tl.values = true := by
  decide +kernel
theorem c1942tr_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942tr.values = true := by
  decide +kernel
theorem c1942t_closed : every (GhostNGram.checkLocal c1942M c1942S 1) c1942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1942tl c1942tr (by decide +kernel) c1942tl_closed c1942tr_closed
noncomputable def c1942 : VerifiedNonhalting4 := ⟨c1942M,
  GhostNGram.check_neverHalts c1942M c1942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1942t_closed)⟩
noncomputable def c1943M : Machine 4 := unpackMachine4 25068933257
noncomputable def c1943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3f703d03f40f13f33fcc0fc4ccc3fc3ff0f3c0030f0c0cf00fc03cc
noncomputable def c1943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fcffe30f8cfe3ff7cfd0ff73fdfff7c33
noncomputable def c1943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1943tl c1943tr
noncomputable def c1943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1943t⟩
theorem c1943tl_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tl.values = true := by
  decide +kernel
theorem c1943tr_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943tr.values = true := by
  decide +kernel
theorem c1943t_closed : every (GhostNGram.checkLocal c1943M c1943S 1) c1943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1943tl c1943tr (by decide +kernel) c1943tl_closed c1943tr_closed
noncomputable def c1943 : VerifiedNonhalting4 := ⟨c1943M,
  GhostNGram.check_neverHalts c1943M c1943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1943t_closed)⟩
noncomputable def c1944M : Machine 4 := unpackMachine4 2028933277
noncomputable def c1944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33fcc03c43cc00c3030f0c33cc
noncomputable def c1944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fef0ccc3ef3c4cfdf3f7c3e
noncomputable def c1944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1944tl c1944tr
noncomputable def c1944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1944t⟩
theorem c1944tl_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tl.values = true := by
  decide +kernel
theorem c1944tr_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944tr.values = true := by
  decide +kernel
theorem c1944t_closed : every (GhostNGram.checkLocal c1944M c1944S 1) c1944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1944tl c1944tr (by decide +kernel) c1944tl_closed c1944tr_closed
noncomputable def c1944 : VerifiedNonhalting4 := ⟨c1944M,
  GhostNGram.check_neverHalts c1944M c1944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1944t_closed)⟩
noncomputable def c1945M : Machine 4 := unpackMachine4 5868933277
noncomputable def c1945tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300f10f333cc3f333f03fc3c3000c0c300fc3ff0
noncomputable def c1945tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff4cfdf3f43fdffc40fd0fc73f13fc70fd
noncomputable def c1945tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1945tll c1945tlr
noncomputable def c1945trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cfc333ffbffe00cfcfe0ffb0fe30f80fe33fb3fe
noncomputable def c1945trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfc03cc0ff03cccf
noncomputable def c1945tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1945trl c1945trr
noncomputable def c1945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1945tl c1945tr
noncomputable def c1945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1945t⟩
theorem c1945tll_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tll.values = true := by
  decide +kernel
theorem c1945tlr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tlr.values = true := by
  decide +kernel
theorem c1945tl_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1945tll c1945tlr (by decide +kernel) c1945tll_closed c1945tlr_closed
theorem c1945trl_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945trl.values = true := by
  decide +kernel
theorem c1945trr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945trr.values = true := by
  decide +kernel
theorem c1945tr_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1945trl c1945trr (by decide +kernel) c1945trl_closed c1945trr_closed
theorem c1945t_closed : every (GhostNGram.checkLocal c1945M c1945S 1) c1945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1945tl c1945tr (by decide +kernel) c1945tl_closed c1945tr_closed
noncomputable def c1945 : VerifiedNonhalting4 := ⟨c1945M,
  GhostNGram.check_neverHalts c1945M c1945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1945t_closed)⟩
noncomputable def c1946M : Machine 4 := unpackMachine4 9708933277
noncomputable def c1946tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x5e348085f6970000500c74f685e32000df69700000318752444978cc61d491000120217da5c4978c000084c000003d8752140001400df68b085e3000003000000000000c0052c70000030000001d3d50c0125e300c7483c
noncomputable def c1946tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x125e331d3d14900568000c7574000574f61d2d00044031874b578d100c61d2d00000c74f4524000031d3d5150052c00037c7400000000c50100048031d3da178d200c74f6800000f543140525e331d3d121
noncomputable def c1946tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 414275378564968) c1946tll c1946tlr
noncomputable def c1946trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x49d3d85dd8015a0000d77e0004803185dd978d100c74b3e5e320000c5dd978d200c6177600015d3d52c3a349700085f8d0001400002c3a32170000df8d01268000c7576349a00031d5d0125c00217e34001100c74b3e
noncomputable def c1946trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2344b0003187749a5c0000321c049731d3e3630125c000c8d8e3497000323630112c000c61dc869700000c0f8c85c00008ccc014b000007030126800215dfa349a0008577e15a5c0000303c014b31d3d857
noncomputable def c1946tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 618037204014974) c1946trl c1946trr
noncomputable def c1946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 618037204163933) c1946tl c1946tr
noncomputable def c1946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x2100c75d3d800c61d3d531d3c000c0000c0000), (unpackWindows 16 3 6 0x4978e349a0126a321a0056a34970125e32175e34800125e34400110052d78c8000140000), c1946t⟩
theorem c1946tll_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tll.values = true := by
  decide +kernel
theorem c1946tlr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tlr.values = true := by
  decide +kernel
theorem c1946tl_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 414275378564968) c1946tll c1946tlr (by decide +kernel) c1946tll_closed c1946tlr_closed
theorem c1946trl_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trl.values = true := by
  decide +kernel
theorem c1946trr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946trr.values = true := by
  decide +kernel
theorem c1946tr_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 618037204014974) c1946trl c1946trr (by decide +kernel) c1946trl_closed c1946trr_closed
theorem c1946t_closed : every (GhostNGram.checkLocal c1946M c1946S 2) c1946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 618037204163933) c1946tl c1946tr (by decide +kernel) c1946tl_closed c1946tr_closed
noncomputable def c1946 : VerifiedNonhalting4 := ⟨c1946M,
  GhostNGram.check_neverHalts c1946M c1946S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1946t_closed)⟩
noncomputable def c1947M : Machine 4 := unpackMachine4 10988933277
noncomputable def c1947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdff300f1c3c73cc00c3c300f30fcc
noncomputable def c1947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc33f0cc0fe00fb03e30fb0fe
noncomputable def c1947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1947tl c1947tr
noncomputable def c1947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1947t⟩
theorem c1947tl_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tl.values = true := by
  decide +kernel
theorem c1947tr_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947tr.values = true := by
  decide +kernel
theorem c1947t_closed : every (GhostNGram.checkLocal c1947M c1947S 1) c1947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1947tl c1947tr (by decide +kernel) c1947tl_closed c1947tr_closed
noncomputable def c1947 : VerifiedNonhalting4 := ⟨c1947M,
  GhostNGram.check_neverHalts c1947M c1947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1947t_closed)⟩
noncomputable def c1948M : Machine 4 := unpackMachine4 12268933277
noncomputable def c1948tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f000f33f0f03ccc3f330ff3c03c303f0c0f030000c03030fc0c3fc30
noncomputable def c1948tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f800fe3f3f4f3fd0c0f830fd3c3f40ff10ff3000f1003f43cfd
noncomputable def c1948tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c1948tll c1948tlr
noncomputable def c1948trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc00f0f0ccfc333cccc00330c0ccc3fe033f8ccfe0cff8f033
noncomputable def c1948trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf33cfccfccc3f30cf3c33f3c0f30c3ccc0fcc03c0c0f0f03c330f
noncomputable def c1948tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c1948trl c1948trr
noncomputable def c1948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49406) c1948tl c1948tr
noncomputable def c1948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c1948t⟩
theorem c1948tll_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tll.values = true := by
  decide +kernel
theorem c1948tlr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tlr.values = true := by
  decide +kernel
theorem c1948tl_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c1948tll c1948tlr (by decide +kernel) c1948tll_closed c1948tlr_closed
theorem c1948trl_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948trl.values = true := by
  decide +kernel
theorem c1948trr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948trr.values = true := by
  decide +kernel
theorem c1948tr_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c1948trl c1948trr (by decide +kernel) c1948trl_closed c1948trr_closed
theorem c1948t_closed : every (GhostNGram.checkLocal c1948M c1948S 2) c1948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49406) c1948tl c1948tr (by decide +kernel) c1948tl_closed c1948tr_closed
noncomputable def c1948 : VerifiedNonhalting4 := ⟨c1948M,
  GhostNGram.check_neverHalts c1948M c1948S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1948t_closed)⟩
noncomputable def c1949M : Machine 4 := unpackMachine4 14828933277
noncomputable def c1949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc3fbc3330f8cfdf3f40fe03c4fccff303cc00c3c30cf330f1
noncomputable def c1949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1949t⟩
theorem c1949t_closed : every (GhostNGram.checkLocal c1949M c1949S 1) c1949t.values = true := by
  decide +kernel
noncomputable def c1949 : VerifiedNonhalting4 := ⟨c1949M,
  GhostNGram.check_neverHalts c1949M c1949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1949t_closed)⟩
noncomputable def c1950M : Machine 4 := unpackMachine4 18668933277
noncomputable def c1950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc3fbc3330f8cfdf3f40fe03c4fccff303cc00c3c30cf330f1
noncomputable def c1950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1950t⟩
theorem c1950t_closed : every (GhostNGram.checkLocal c1950M c1950S 1) c1950t.values = true := by
  decide +kernel
noncomputable def c1950 : VerifiedNonhalting4 := ⟨c1950M,
  GhostNGram.check_neverHalts c1950M c1950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1950t_closed)⟩
noncomputable def c1951M : Machine 4 := unpackMachine4 21228933277
noncomputable def c1951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1cf30fccff330cc00c3c3003303cc
noncomputable def c1951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fc3f8c33f0ccc3e33f7cfd00f80fe
noncomputable def c1951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c1951tl c1951tr
noncomputable def c1951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1951t⟩
theorem c1951tl_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tl.values = true := by
  decide +kernel
theorem c1951tr_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951tr.values = true := by
  decide +kernel
theorem c1951t_closed : every (GhostNGram.checkLocal c1951M c1951S 1) c1951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c1951tl c1951tr (by decide +kernel) c1951tl_closed c1951tr_closed
noncomputable def c1951 : VerifiedNonhalting4 := ⟨c1951M,
  GhostNGram.check_neverHalts c1951M c1951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1951t_closed)⟩
noncomputable def c1952M : Machine 4 := unpackMachine4 22508933277
noncomputable def c1952tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff303cccf30fcccfc0ff000c3c300fc3ff0
noncomputable def c1952tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f4ff1c3c43f1cfc7ff1
noncomputable def c1952tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1952tll c1952tlr
noncomputable def c1952trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fec3f8cfef3f8c3ecff4ffdfff40fe
noncomputable def c1952trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcc3f3ffbffef0cfc3f
noncomputable def c1952tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1952trl c1952trr
noncomputable def c1952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1952tl c1952tr
noncomputable def c1952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1952t⟩
theorem c1952tll_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tll.values = true := by
  decide +kernel
theorem c1952tlr_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tlr.values = true := by
  decide +kernel
theorem c1952tl_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1952tll c1952tlr (by decide +kernel) c1952tll_closed c1952tlr_closed
theorem c1952trl_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952trl.values = true := by
  decide +kernel
theorem c1952trr_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952trr.values = true := by
  decide +kernel
theorem c1952tr_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1952trl c1952trr (by decide +kernel) c1952trl_closed c1952trr_closed
theorem c1952t_closed : every (GhostNGram.checkLocal c1952M c1952S 1) c1952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1952tl c1952tr (by decide +kernel) c1952tl_closed c1952tr_closed
noncomputable def c1952 : VerifiedNonhalting4 := ⟨c1952M,
  GhostNGram.check_neverHalts c1952M c1952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1952t_closed)⟩
noncomputable def c1953M : Machine 4 := unpackMachine4 23788933277
noncomputable def c1953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3fc3fbc3330f8cfdf3f40fe03c4fccff303cc00c3c30cf330f1
noncomputable def c1953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1953t⟩
theorem c1953t_closed : every (GhostNGram.checkLocal c1953M c1953S 1) c1953t.values = true := by
  decide +kernel
noncomputable def c1953 : VerifiedNonhalting4 := ⟨c1953M,
  GhostNGram.check_neverHalts c1953M c1953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1953t_closed)⟩
noncomputable def c1954M : Machine 4 := unpackMachine4 25068933277
noncomputable def c1954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdff300f1c3c43cccf30ccc00c3c30f330fcc
noncomputable def c1954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff3fcfff330ffc330fcf0fe30f80fe30cf3f3
noncomputable def c1954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1954tl c1954tr
noncomputable def c1954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1954t⟩
theorem c1954tl_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tl.values = true := by
  decide +kernel
theorem c1954tr_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954tr.values = true := by
  decide +kernel
theorem c1954t_closed : every (GhostNGram.checkLocal c1954M c1954S 1) c1954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1954tl c1954tr (by decide +kernel) c1954tl_closed c1954tr_closed
noncomputable def c1954 : VerifiedNonhalting4 := ⟨c1954M,
  GhostNGram.check_neverHalts c1954M c1954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1954t_closed)⟩
noncomputable def c1955M : Machine 4 := unpackMachine4 4588933297
noncomputable def c1955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33fc33033cc3ef3f403e30cf0f1ff300f1cf30030f0c03cc3f30cfd
noncomputable def c1955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1955t⟩
theorem c1955t_closed : every (GhostNGram.checkLocal c1955M c1955S 1) c1955t.values = true := by
  decide +kernel
noncomputable def c1955 : VerifiedNonhalting4 := ⟨c1955M,
  GhostNGram.check_neverHalts c1955M c1955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1955t_closed)⟩
noncomputable def c1956M : Machine 4 := unpackMachine4 17388933297
noncomputable def c1956t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff30f8cfdf3f7c3303c4fccff303cc00c3c30cf330f1
noncomputable def c1956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1956t⟩
theorem c1956t_closed : every (GhostNGram.checkLocal c1956M c1956S 1) c1956t.values = true := by
  decide +kernel
noncomputable def c1956 : VerifiedNonhalting4 := ⟨c1956M,
  GhostNGram.check_neverHalts c1956M c1956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1956t_closed)⟩
noncomputable def c1957M : Machine 4 := unpackMachine4 748933337
noncomputable def c1957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cf33030c3033c0c3c33cf0ffc033000c3c30fcc000c
noncomputable def c1957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efccfcfd3ff40f13f33fcc33f7ffd
noncomputable def c1957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1957tl c1957tr
noncomputable def c1957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1957t⟩
theorem c1957tl_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tl.values = true := by
  decide +kernel
theorem c1957tr_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957tr.values = true := by
  decide +kernel
theorem c1957t_closed : every (GhostNGram.checkLocal c1957M c1957S 1) c1957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1957tl c1957tr (by decide +kernel) c1957tl_closed c1957tr_closed
noncomputable def c1957 : VerifiedNonhalting4 := ⟨c1957M,
  GhostNGram.check_neverHalts c1957M c1957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1957t_closed)⟩
noncomputable def c1958M : Machine 4 := unpackMachine4 8428933357
noncomputable def c1958tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c403f10cf30300c0f0303fccfcfc000f0033c3fc30000c3f030ffcc3fff0
noncomputable def c1958tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f03cff0f3fcccf0333f0ccf00f0c3f8303e0f0f8fcfd03cf4f0fd3fff43cfe
noncomputable def c1958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c1958tl c1958tr
noncomputable def c1958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1958t⟩
theorem c1958tl_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tl.values = true := by
  decide +kernel
theorem c1958tr_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958tr.values = true := by
  decide +kernel
theorem c1958t_closed : every (GhostNGram.checkLocal c1958M c1958S 2) c1958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c1958tl c1958tr (by decide +kernel) c1958tl_closed c1958tr_closed
noncomputable def c1958 : VerifiedNonhalting4 := ⟨c1958M,
  GhostNGram.check_neverHalts c1958M c1958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1958t_closed)⟩
noncomputable def c1959M : Machine 4 := unpackMachine4 10988933357
noncomputable def c1959tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf43fcc003c403f1fcfc3fff0000c3f030033c033cc
noncomputable def c1959tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff0f3c0ccff333c03c30fe3fff4303e0f0f83cfe
noncomputable def c1959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1959tl c1959tr
noncomputable def c1959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1959t⟩
theorem c1959tl_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tl.values = true := by
  decide +kernel
theorem c1959tr_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959tr.values = true := by
  decide +kernel
theorem c1959t_closed : every (GhostNGram.checkLocal c1959M c1959S 2) c1959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1959tl c1959tr (by decide +kernel) c1959tl_closed c1959tr_closed
noncomputable def c1959 : VerifiedNonhalting4 := ⟨c1959M,
  GhostNGram.check_neverHalts c1959M c1959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1959t_closed)⟩
noncomputable def c1960M : Machine 4 := unpackMachine4 12268933357
noncomputable def c1960tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f3f0fc3c00cf0ff3c3fc30fccc3f030000c030300f0c3ff30
noncomputable def c1960tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fd3fff400fd3c3f4fcfd00fc40ff10cf303fcc003c40f3d
noncomputable def c1960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1960tll c1960tlr
noncomputable def c1960trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c300f3f0ccf3333fccc3ffe000cc3cfe0f0f830fe0cff8f033
noncomputable def c1960trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3cff0f3c33cfccf0cc3cf30f0303c3c0f3f03c3f0f
noncomputable def c1960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c1960trl c1960trr
noncomputable def c1960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1960tl c1960tr
noncomputable def c1960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1960t⟩
theorem c1960tll_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tll.values = true := by
  decide +kernel
theorem c1960tlr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tlr.values = true := by
  decide +kernel
theorem c1960tl_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1960tll c1960tlr (by decide +kernel) c1960tll_closed c1960tlr_closed
theorem c1960trl_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960trl.values = true := by
  decide +kernel
theorem c1960trr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960trr.values = true := by
  decide +kernel
theorem c1960tr_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c1960trl c1960trr (by decide +kernel) c1960trl_closed c1960trr_closed
theorem c1960t_closed : every (GhostNGram.checkLocal c1960M c1960S 2) c1960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1960tl c1960tr (by decide +kernel) c1960tl_closed c1960tr_closed
noncomputable def c1960 : VerifiedNonhalting4 := ⟨c1960M,
  GhostNGram.check_neverHalts c1960M c1960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1960t_closed)⟩
noncomputable def c1961M : Machine 4 := unpackMachine4 14828933357
noncomputable def c1961tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10cf303fcc003c7f3f0000c3f030033c3fff0
noncomputable def c1961tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfcf0333c0fc30fe3c3f4fffd0c0f83cfe
noncomputable def c1961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c1961tl c1961tr
noncomputable def c1961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1961t⟩
theorem c1961tl_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tl.values = true := by
  decide +kernel
theorem c1961tr_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961tr.values = true := by
  decide +kernel
theorem c1961t_closed : every (GhostNGram.checkLocal c1961M c1961S 2) c1961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c1961tl c1961tr (by decide +kernel) c1961tl_closed c1961tr_closed
noncomputable def c1961 : VerifiedNonhalting4 := ⟨c1961M,
  GhostNGram.check_neverHalts c1961M c1961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1961t_closed)⟩
noncomputable def c1962M : Machine 4 := unpackMachine4 21228933357
noncomputable def c1962tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33d0cf3000f100fc430cc000c3f030033c03ccc
noncomputable def c1962tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfcf03f3ccfc3cfe3c3f4303e0c3f8f033
noncomputable def c1962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c1962tl c1962tr
noncomputable def c1962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1962t⟩
theorem c1962tl_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tl.values = true := by
  decide +kernel
theorem c1962tr_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962tr.values = true := by
  decide +kernel
theorem c1962t_closed : every (GhostNGram.checkLocal c1962M c1962S 2) c1962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c1962tl c1962tr (by decide +kernel) c1962tl_closed c1962tr_closed
noncomputable def c1962 : VerifiedNonhalting4 := ⟨c1962M,
  GhostNGram.check_neverHalts c1962M c1962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1962t_closed)⟩
noncomputable def c1963M : Machine 4 := unpackMachine4 23788933357
noncomputable def c1963t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fcff3f0f3f8303e0c3f8f03303cf400f100fc40cf0000c3f0300cf30f0fd
noncomputable def c1963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1963t⟩
theorem c1963t_closed : every (GhostNGram.checkLocal c1963M c1963S 2) c1963t.values = true := by
  decide +kernel
noncomputable def c1963 : VerifiedNonhalting4 := ⟨c1963M,
  GhostNGram.check_neverHalts c1963M c1963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1963t_closed)⟩
noncomputable def c1964M : Machine 4 := unpackMachine4 25068933357
noncomputable def c1964tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303e00fc40f3d3c3f433cc000c3f030033c000f1
noncomputable def c1964tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc30ff0f3fcf03f0f3f8f03303fccff3f
noncomputable def c1964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1964tl c1964tr
noncomputable def c1964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1964t⟩
theorem c1964tl_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tl.values = true := by
  decide +kernel
theorem c1964tr_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964tr.values = true := by
  decide +kernel
theorem c1964t_closed : every (GhostNGram.checkLocal c1964M c1964S 2) c1964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1964tl c1964tr (by decide +kernel) c1964tl_closed c1964tr_closed
noncomputable def c1964 : VerifiedNonhalting4 := ⟨c1964M,
  GhostNGram.check_neverHalts c1964M c1964S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1964t_closed)⟩
noncomputable def c1965M : Machine 4 := unpackMachine4 748933377
noncomputable def c1965tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fbf03efc3f400f13c3f4303e3cf33f0cc0cf33f00c000c3f0303c333f3cc
noncomputable def c1965tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f3fcfcff0f3fc0ccf0f30cfccff3effcf80f3e3ccfbf33e0fcf8f033
noncomputable def c1965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1965tl c1965tr
noncomputable def c1965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1965t⟩
theorem c1965tl_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tl.values = true := by
  decide +kernel
theorem c1965tr_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965tr.values = true := by
  decide +kernel
theorem c1965t_closed : every (GhostNGram.checkLocal c1965M c1965S 2) c1965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1965tl c1965tr (by decide +kernel) c1965tl_closed c1965tr_closed
noncomputable def c1965 : VerifiedNonhalting4 := ⟨c1965M,
  GhostNGram.check_neverHalts c1965M c1965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1965t_closed)⟩
noncomputable def c1966M : Machine 4 := unpackMachine4 748933437
noncomputable def c1966t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef0cccfdfff00f1f3f7cfc0ff3c3c00c3c3033f0ffc
noncomputable def c1966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1966t⟩
theorem c1966t_closed : every (GhostNGram.checkLocal c1966M c1966S 1) c1966t.values = true := by
  decide +kernel
noncomputable def c1966 : VerifiedNonhalting4 := ⟨c1966M,
  GhostNGram.check_neverHalts c1966M c1966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1966t_closed)⟩
noncomputable def c1967M : Machine 4 := unpackMachine4 748933457
noncomputable def c1967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccfdf3f4c3e3ff3ffc00c3c300ff00f1
noncomputable def c1967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1967t⟩
theorem c1967t_closed : every (GhostNGram.checkLocal c1967M c1967S 1) c1967t.values = true := by
  decide +kernel
noncomputable def c1967 : VerifiedNonhalting4 := ⟨c1967M,
  GhostNGram.check_neverHalts c1967M c1967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1967t_closed)⟩
noncomputable def c1968M : Machine 4 := unpackMachine4 2028933477
noncomputable def c1968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7ffc03c43fc00c3030f0c0ffc
noncomputable def c1968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03fcfef0cfc3e33f7cfd30f8cfe
noncomputable def c1968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1968tl c1968tr
noncomputable def c1968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1968t⟩
theorem c1968tl_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tl.values = true := by
  decide +kernel
theorem c1968tr_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968tr.values = true := by
  decide +kernel
theorem c1968t_closed : every (GhostNGram.checkLocal c1968M c1968S 1) c1968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1968tl c1968tr (by decide +kernel) c1968tl_closed c1968tr_closed
noncomputable def c1968 : VerifiedNonhalting4 := ⟨c1968M,
  GhostNGram.check_neverHalts c1968M c1968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1968t_closed)⟩
noncomputable def c1969M : Machine 4 := unpackMachine4 5868933477
noncomputable def c1969tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff3ff00ff33fc0fc33f000c0c30f0c0ff0
noncomputable def c1969tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfdcfc4ff103c70f10fc7ff1
noncomputable def c1969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1969tll c1969tlr
noncomputable def c1969trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccffefff803330f8cfecff4ffdfff7cfe
noncomputable def c1969trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cfcf3c0cf003f00ff03f0cf
noncomputable def c1969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1969trl c1969trr
noncomputable def c1969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1969tl c1969tr
noncomputable def c1969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1969t⟩
theorem c1969tll_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tll.values = true := by
  decide +kernel
theorem c1969tlr_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tlr.values = true := by
  decide +kernel
theorem c1969tl_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1969tll c1969tlr (by decide +kernel) c1969tll_closed c1969tlr_closed
theorem c1969trl_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969trl.values = true := by
  decide +kernel
theorem c1969trr_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969trr.values = true := by
  decide +kernel
theorem c1969tr_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1969trl c1969trr (by decide +kernel) c1969trl_closed c1969trr_closed
theorem c1969t_closed : every (GhostNGram.checkLocal c1969M c1969S 1) c1969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1969tl c1969tr (by decide +kernel) c1969tl_closed c1969tr_closed
noncomputable def c1969 : VerifiedNonhalting4 := ⟨c1969M,
  GhostNGram.check_neverHalts c1969M c1969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1969t_closed)⟩
noncomputable def c1970M : Machine 4 := unpackMachine4 9708933477
noncomputable def c1970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c3c3003f3cfc
noncomputable def c1970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33fbcfef0ccc3ef0f4cfdf3f7c3e
noncomputable def c1970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1970tl c1970tr
noncomputable def c1970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1970t⟩
theorem c1970tl_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tl.values = true := by
  decide +kernel
theorem c1970tr_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970tr.values = true := by
  decide +kernel
theorem c1970t_closed : every (GhostNGram.checkLocal c1970M c1970S 1) c1970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1970tl c1970tr (by decide +kernel) c1970tl_closed c1970tr_closed
noncomputable def c1970 : VerifiedNonhalting4 := ⟨c1970M,
  GhostNGram.check_neverHalts c1970M c1970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1970t_closed)⟩
noncomputable def c1971M : Machine 4 := unpackMachine4 10988933477
noncomputable def c1971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc0f33f8c3ef0fbcfe33f7ffc03c43fc00c3c303ff3cfd
noncomputable def c1971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1971t⟩
theorem c1971t_closed : every (GhostNGram.checkLocal c1971M c1971S 1) c1971t.values = true := by
  decide +kernel
noncomputable def c1971 : VerifiedNonhalting4 := ⟨c1971M,
  GhostNGram.check_neverHalts c1971M c1971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1971t_closed)⟩
noncomputable def c1972M : Machine 4 := unpackMachine4 12268933477
noncomputable def c1972tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff3f0f0ff3c003f00f0c3fc30000c03030fc0c3f330
noncomputable def c1972tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3f8303e0f0f8f0fe3c3f4fcfd003c40ff1003f4f3fd
noncomputable def c1972tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c1972tll c1972tlr
noncomputable def c1972trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c300f3c03ff00f3f0ccf3333cff800333c0cc000f
noncomputable def c1972trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccf3c33ff0cf3f33cf30f3f03ffc0f0cc3ff30f
noncomputable def c1972tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15375) c1972trl c1972trr
noncomputable def c1972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c1972tl c1972tr
noncomputable def c1972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c1972t⟩
theorem c1972tll_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tll.values = true := by
  decide +kernel
theorem c1972tlr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tlr.values = true := by
  decide +kernel
theorem c1972tl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c1972tll c1972tlr (by decide +kernel) c1972tll_closed c1972tlr_closed
theorem c1972trl_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972trl.values = true := by
  decide +kernel
theorem c1972trr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972trr.values = true := by
  decide +kernel
theorem c1972tr_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15375) c1972trl c1972trr (by decide +kernel) c1972trl_closed c1972trr_closed
theorem c1972t_closed : every (GhostNGram.checkLocal c1972M c1972S 2) c1972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c1972tl c1972tr (by decide +kernel) c1972tl_closed c1972tr_closed
noncomputable def c1972 : VerifiedNonhalting4 := ⟨c1972M,
  GhostNGram.check_neverHalts c1972M c1972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1972t_closed)⟩
noncomputable def c1973M : Machine 4 := unpackMachine4 14828933477
noncomputable def c1973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccfef3f4c3ef3fbffc03c43fc00c3c303ff0cfd
noncomputable def c1973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1973t⟩
theorem c1973t_closed : every (GhostNGram.checkLocal c1973M c1973S 1) c1973t.values = true := by
  decide +kernel
noncomputable def c1973 : VerifiedNonhalting4 := ⟨c1973M,
  GhostNGram.check_neverHalts c1973M c1973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1973t_closed)⟩
noncomputable def c1974M : Machine 4 := unpackMachine4 18668933477
noncomputable def c1974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccfef3f4c3ef3fbffc03c43fc00c3c303ff0cfd
noncomputable def c1974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1974t⟩
theorem c1974t_closed : every (GhostNGram.checkLocal c1974M c1974S 1) c1974t.values = true := by
  decide +kernel
noncomputable def c1974 : VerifiedNonhalting4 := ⟨c1974M,
  GhostNGram.check_neverHalts c1974M c1974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1974t_closed)⟩
noncomputable def c1975M : Machine 4 := unpackMachine4 21228933477
noncomputable def c1975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffcfef0cfc3ef3f4c3e33f80f13ff3ffcf3f0030f0c0cfc0ff0cfd
noncomputable def c1975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1975t⟩
theorem c1975t_closed : every (GhostNGram.checkLocal c1975M c1975S 1) c1975t.values = true := by
  decide +kernel
noncomputable def c1975 : VerifiedNonhalting4 := ⟨c1975M,
  GhostNGram.check_neverHalts c1975M c1975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1975t_closed)⟩
noncomputable def c1976M : Machine 4 := unpackMachine4 22508933477
noncomputable def c1976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccfef3f4c3ef3fbffc03c43fc00c3c303ff0cfd
noncomputable def c1976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1976t⟩
theorem c1976t_closed : every (GhostNGram.checkLocal c1976M c1976S 1) c1976t.values = true := by
  decide +kernel
noncomputable def c1976 : VerifiedNonhalting4 := ⟨c1976M,
  GhostNGram.check_neverHalts c1976M c1976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1976t_closed)⟩
noncomputable def c1977M : Machine 4 := unpackMachine4 23788933477
noncomputable def c1977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccfef3f4c3ef3fbffc03c43fc00c3c303ff0cfd
noncomputable def c1977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1977t⟩
theorem c1977t_closed : every (GhostNGram.checkLocal c1977M c1977S 1) c1977t.values = true := by
  decide +kernel
noncomputable def c1977 : VerifiedNonhalting4 := ⟨c1977M,
  GhostNGram.check_neverHalts c1977M c1977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1977t_closed)⟩
noncomputable def c1978M : Machine 4 := unpackMachine4 25068933477
noncomputable def c1978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f80f133f7cfd0ff0ffc00c3c3033f3ffc
noncomputable def c1978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fff0cc3f3f3f8ffefffbc3f
noncomputable def c1978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1978tl c1978tr
noncomputable def c1978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1978t⟩
theorem c1978tl_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tl.values = true := by
  decide +kernel
theorem c1978tr_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978tr.values = true := by
  decide +kernel
theorem c1978t_closed : every (GhostNGram.checkLocal c1978M c1978S 1) c1978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1978tl c1978tr (by decide +kernel) c1978tl_closed c1978tr_closed
noncomputable def c1978 : VerifiedNonhalting4 := ⟨c1978M,
  GhostNGram.check_neverHalts c1978M c1978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1978t_closed)⟩
noncomputable def c1979M : Machine 4 := unpackMachine4 3308933497
noncomputable def c1979tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3f4c0fdf03f40ff103ff000f1f00f4fff003fc03ff00cfc00030fc0c0f0f03cfc033fc
noncomputable def c1979tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3cf3c3fcf3c33c3ffe3c0cc33cf0c0fbcffd0fff40ffdf0ff433fd33ff433fe
noncomputable def c1979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1979tl c1979tr
noncomputable def c1979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1979t⟩
theorem c1979tl_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tl.values = true := by
  decide +kernel
theorem c1979tr_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979tr.values = true := by
  decide +kernel
theorem c1979t_closed : every (GhostNGram.checkLocal c1979M c1979S 2) c1979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1979tl c1979tr (by decide +kernel) c1979tl_closed c1979tr_closed
noncomputable def c1979 : VerifiedNonhalting4 := ⟨c1979M,
  GhostNGram.check_neverHalts c1979M c1979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1979t_closed)⟩
noncomputable def c1980M : Machine 4 := unpackMachine4 4588933497
noncomputable def c1980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333cc3ef3f703e30cf0f1fff00f1cff0030f0c03fc3ff0cfd
noncomputable def c1980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1980t⟩
theorem c1980t_closed : every (GhostNGram.checkLocal c1980M c1980S 1) c1980t.values = true := by
  decide +kernel
noncomputable def c1980 : VerifiedNonhalting4 := ⟨c1980M,
  GhostNGram.check_neverHalts c1980M c1980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1980t_closed)⟩
noncomputable def c1981M : Machine 4 := unpackMachine4 17388933497
noncomputable def c1981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc3ef3f4c3ef0cfffc03c43fc00c3c303ff0cfd
noncomputable def c1981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1981t⟩
theorem c1981t_closed : every (GhostNGram.checkLocal c1981M c1981S 1) c1981t.values = true := by
  decide +kernel
noncomputable def c1981 : VerifiedNonhalting4 := ⟨c1981M,
  GhostNGram.check_neverHalts c1981M c1981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1981t_closed)⟩
noncomputable def c1982M : Machine 4 := unpackMachine4 3308933537
noncomputable def c1982tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f7c0fd03ff000f103fc40ff03ffc0f0f0000c3f0303cfc033fc
noncomputable def c1982tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3c3ffe3c0ccf0cf0fff4303ef0ff433fdf3ff433fe
noncomputable def c1982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1982tl c1982tr
noncomputable def c1982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1982t⟩
theorem c1982tl_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tl.values = true := by
  decide +kernel
theorem c1982tr_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982tr.values = true := by
  decide +kernel
theorem c1982t_closed : every (GhostNGram.checkLocal c1982M c1982S 2) c1982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1982tl c1982tr (by decide +kernel) c1982tl_closed c1982tr_closed
noncomputable def c1982 : VerifiedNonhalting4 := ⟨c1982M,
  GhostNGram.check_neverHalts c1982M c1982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1982t_closed)⟩
noncomputable def c1983M : Machine 4 := unpackMachine4 4588933537
noncomputable def c1983tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x9aa79ee7aa12e9e7b9ea89aa77ee7aa14da007bba4736801eee912e9dfb9ea800019ee6250000773118000003dde252893800018000000000600a9380001800001bbc4600002807bba4
noncomputable def c1983tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa976efdcb554d5dcf73355356efdcb56d12000f674002f73dca574d5bbf72d40005e232810001988ca052e68f77ed001539ee7ae26a68f77ed00000000ca040548003d9d
noncomputable def c1983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22783172280) c1983tll c1983tlr
noncomputable def c1983trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x54d5dcf6799d35773d9e674d5bbf6798a97007b6de54d5bbf6798a976efd9e654d401edb78002eef148e000bdcc52394da000048e2a5ddcf7334002800048e73680001239d35007b6de
noncomputable def c1983trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26a9e7b95774ba79ee55de6a9dfb95779aa63ddd5dd2e98f775774ba77ee55dc054e7b97479a9a000e9bc0548f7774701520000e0db44800038301537ee5d1d2e68003a6f
noncomputable def c1983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727853554150) c1983trl c1983trr
noncomputable def c1983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2007216938189) c1983tl c1983tr
noncomputable def c1983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3b9eeefd00f79ee6fdc8f77ee63bbc40018000), (unpackWindows 13 3 5 0x39b45368974e6a9952e4b9b3535d352a6a6d1202a40028000), c1983t⟩
theorem c1983tll_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tll.values = true := by
  decide +kernel
theorem c1983tlr_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tlr.values = true := by
  decide +kernel
theorem c1983tl_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22783172280) c1983tll c1983tlr (by decide +kernel) c1983tll_closed c1983tlr_closed
theorem c1983trl_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983trl.values = true := by
  decide +kernel
theorem c1983trr_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983trr.values = true := by
  decide +kernel
theorem c1983tr_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727853554150) c1983trl c1983trr (by decide +kernel) c1983trl_closed c1983trr_closed
theorem c1983t_closed : every (GhostNGram.checkLocal c1983M c1983S 2) c1983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2007216938189) c1983tl c1983tr (by decide +kernel) c1983tl_closed c1983tr_closed
noncomputable def c1983 : VerifiedNonhalting4 := ⟨c1983M,
  GhostNGram.check_neverHalts c1983M c1983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1983t_closed)⟩
noncomputable def c1984M : Machine 4 := unpackMachine4 16108933537
noncomputable def c1984tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf103fc40ffc0fff0fffc3c3f033fc000c3f03003fc0f3fc
noncomputable def c1984tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ffe3c0ccf0ffffff4303e3c3f7f0fdfcff433fe
noncomputable def c1984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c1984tl c1984tr
noncomputable def c1984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1984t⟩
theorem c1984tl_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984tl.values = true := by
  decide +kernel
theorem c1984tr_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984tr.values = true := by
  decide +kernel
theorem c1984t_closed : every (GhostNGram.checkLocal c1984M c1984S 2) c1984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c1984tl c1984tr (by decide +kernel) c1984tl_closed c1984tr_closed
noncomputable def c1984 : VerifiedNonhalting4 := ⟨c1984M,
  GhostNGram.check_neverHalts c1984M c1984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1984t_closed)⟩
noncomputable def c1985M : Machine 4 := unpackMachine4 17388933537
noncomputable def c1985tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb79de6900004ef3794000a01d6691ab880759a4000159bc6000005e6f18000000000600a9380001808a4e00006000000eb3794
noncomputable def c1985tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1378ca052d58eb3bc45b563acef10000000328101533bceed12d5cef3bb46adb59de6b0a96de779ac6adb79de6b16d5cef3bb4
noncomputable def c1985tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727684970924) c1985tll c1985tlr
noncomputable def c1985trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a5b79dd739ab680755ce2a5b59dd739ab6d6775ce000b59bd238002de6f48e5c52000ea74002800048e6ae20001238a9680755ce
noncomputable def c1985trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5b573bcdb7d2d58eb36df5b563acdb7d2d5cef36df01533bcdafd2d580038d701520000e0d714800038301523acdafd6d580038d7
noncomputable def c1985tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1835794920910) c1985trl c1985trr
noncomputable def c1985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682811037) c1985tl c1985tr
noncomputable def c1985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5e77acee01d67798eb3bcdf59bc0018000), (unpackWindows 9 3 5 0x35716ada54b56d5a5ab5c5202a40028000), c1985t⟩
theorem c1985tll_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985tll.values = true := by
  decide +kernel
theorem c1985tlr_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985tlr.values = true := by
  decide +kernel
theorem c1985tl_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727684970924) c1985tll c1985tlr (by decide +kernel) c1985tll_closed c1985tlr_closed
theorem c1985trl_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985trl.values = true := by
  decide +kernel
theorem c1985trr_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985trr.values = true := by
  decide +kernel
theorem c1985tr_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1835794920910) c1985trl c1985trr (by decide +kernel) c1985trl_closed c1985trr_closed
theorem c1985t_closed : every (GhostNGram.checkLocal c1985M c1985S 2) c1985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682811037) c1985tl c1985tr (by decide +kernel) c1985tl_closed c1985tr_closed
noncomputable def c1985 : VerifiedNonhalting4 := ⟨c1985M,
  GhostNGram.check_neverHalts c1985M c1985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1985t_closed)⟩
noncomputable def c1986M : Machine 4 := unpackMachine4 3308933557
noncomputable def c1986tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f7c0fd03ff000f103fc40ff03ffc0f0f0000c3f0303cfc033fc
noncomputable def c1986tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf0fff8f0333c33c3ffd0c0f80ffdf0ff433fdf3ff433fe
noncomputable def c1986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c1986tl c1986tr
noncomputable def c1986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1986t⟩
theorem c1986tl_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986tl.values = true := by
  decide +kernel
theorem c1986tr_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986tr.values = true := by
  decide +kernel
theorem c1986t_closed : every (GhostNGram.checkLocal c1986M c1986S 2) c1986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c1986tl c1986tr (by decide +kernel) c1986tl_closed c1986tr_closed
noncomputable def c1986 : VerifiedNonhalting4 := ⟨c1986M,
  GhostNGram.check_neverHalts c1986M c1986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1986t_closed)⟩
noncomputable def c1987M : Machine 4 := unpackMachine4 4588933557
noncomputable def c1987tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16e4800399d4b9639c6ae40000e716950000000ca0400045a32810152000e67400280738a472dc01ce291c93800018000000000600a938000180000138b4602ab700738a4
noncomputable def c1987tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4b96000dd3d755800374f01520000e0d6e48000383015239c5cdca9700735c672ea01cd71aab7000048e000a0001239cb7000048e000b38b523aaba80735c6
noncomputable def c1987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603514342073) c1987tl c1987tr
noncomputable def c1987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x731ce338b40018000), (unpackWindows 11 3 5 0x155d5cbad56e72dc54b9755a5cb5b9202a40028000), c1987t⟩
theorem c1987tl_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tl.values = true := by
  decide +kernel
theorem c1987tr_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987tr.values = true := by
  decide +kernel
theorem c1987t_closed : every (GhostNGram.checkLocal c1987M c1987S 2) c1987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603514342073) c1987tl c1987tr (by decide +kernel) c1987tl_closed c1987tr_closed
noncomputable def c1987 : VerifiedNonhalting4 := ⟨c1987M,
  GhostNGram.check_neverHalts c1987M c1987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1987t_closed)⟩
noncomputable def c1988M : Machine 4 := unpackMachine4 16108933557
noncomputable def c1988tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f4f0fd3fff000f103fc433fc3cff00ff0000c3f0303c3f00ffc
noncomputable def c1988tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff0fff8f0333c3fffffd0c0f80ffd0cff7f3fd0fff433fe
noncomputable def c1988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1988tl c1988tr
noncomputable def c1988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1988t⟩
theorem c1988tl_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tl.values = true := by
  decide +kernel
theorem c1988tr_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988tr.values = true := by
  decide +kernel
theorem c1988t_closed : every (GhostNGram.checkLocal c1988M c1988S 2) c1988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1988tl c1988tr (by decide +kernel) c1988tl_closed c1988tr_closed
noncomputable def c1988 : VerifiedNonhalting4 := ⟨c1988M,
  GhostNGram.check_neverHalts c1988M c1988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1988t_closed)⟩
noncomputable def c1989M : Machine 4 := unpackMachine4 17388933557
noncomputable def c1989tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7adf38d62b1eb780738a4000b58d6290a97ce358ac000138b4600000562d18000000000600a9380001807a4e000060000280738a4
noncomputable def c1989tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1531ac6af56f4800399d4bd639c6af56f58e71abd000039c5a5400046b16957adf58d62b000000032810001168ca04054800399d
noncomputable def c1989tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727953135788) c1989tll c1989tlr
noncomputable def c1989trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a5f58d5719eb780735c62a5f38d5719eb7ce355c6000b38b5238002d62d48e5bd71ac6af4002800048e7ade0001238a9780735c6
noncomputable def c1989trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5bd71ac5f5d2f58e717d75bd639c5f5d2f5c6b17d701531ac5edd2f580037cf01520000e0d6f48000383015239c5edd6f580037cf
noncomputable def c1989tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110932604358) c1989trl c1989trr
noncomputable def c1989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302925613757) c1989tl c1989tr
noncomputable def c1989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x56359c6a01ce3588e71ac5b38b40018000), (unpackWindows 8 3 5 0x7ade54bd6f5a5eb5bd202a40028000), c1989t⟩
theorem c1989tll_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tll.values = true := by
  decide +kernel
theorem c1989tlr_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tlr.values = true := by
  decide +kernel
theorem c1989tl_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727953135788) c1989tll c1989tlr (by decide +kernel) c1989tll_closed c1989tlr_closed
theorem c1989trl_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989trl.values = true := by
  decide +kernel
theorem c1989trr_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989trr.values = true := by
  decide +kernel
theorem c1989tr_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110932604358) c1989trl c1989trr (by decide +kernel) c1989trl_closed c1989trr_closed
theorem c1989t_closed : every (GhostNGram.checkLocal c1989M c1989S 2) c1989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302925613757) c1989tl c1989tr (by decide +kernel) c1989tl_closed c1989tr_closed
noncomputable def c1989 : VerifiedNonhalting4 := ⟨c1989M,
  GhostNGram.check_neverHalts c1989M c1989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1989t_closed)⟩
noncomputable def c1990M : Machine 4 := unpackMachine4 5868933577
noncomputable def c1990tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff000f10cff333fc3cff303f030fc3f030000c0303000fc3c3f0
noncomputable def c1990tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f7f0fdfffc400fdc03f43ff1cffc4cff103fc70ff1f3fc4fff1
noncomputable def c1990tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1990tll c1990tlr
noncomputable def c1990trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffbfffef3ff83ffecfff80ffec3ff8f3fe0cffb33fefcff8cffe
noncomputable def c1990trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3ff3cffc33c33cfccf3cc0cff033f000fc00ccf033f003cf0cf
noncomputable def c1990tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c1990trl c1990trr
noncomputable def c1990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1990tl c1990tr
noncomputable def c1990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1990t⟩
theorem c1990tll_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990tll.values = true := by
  decide +kernel
theorem c1990tlr_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990tlr.values = true := by
  decide +kernel
theorem c1990tl_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1990tll c1990tlr (by decide +kernel) c1990tll_closed c1990tlr_closed
theorem c1990trl_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990trl.values = true := by
  decide +kernel
theorem c1990trr_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990trr.values = true := by
  decide +kernel
theorem c1990tr_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c1990trl c1990trr (by decide +kernel) c1990trl_closed c1990trr_closed
theorem c1990t_closed : every (GhostNGram.checkLocal c1990M c1990S 2) c1990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1990tl c1990tr (by decide +kernel) c1990tl_closed c1990tr_closed
noncomputable def c1990 : VerifiedNonhalting4 := ⟨c1990M,
  GhostNGram.check_neverHalts c1990M c1990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1990t_closed)⟩
noncomputable def c1991M : Machine 4 := unpackMachine4 10988933577
noncomputable def c1991tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f4f3fcfcff000f13c3f3f0fc000c3f030fc0f033fc
noncomputable def c1991tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcf80f3e0fcf8ff3e0ccf8f33e0c0f8f03efc0fbf33e
noncomputable def c1991tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c1991tll c1991tlr
noncomputable def c1991trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0ccfffeffff8f033fcff80ffefc3f833fe3cff83ffe
noncomputable def c1991trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3ff0cf0cf3cf3cffcfcff00ffc3cc33f33cfccf0cf
noncomputable def c1991tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61683) c1991trl c1991trr
noncomputable def c1991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1991tl c1991tr
noncomputable def c1991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1991t⟩
theorem c1991tll_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tll.values = true := by
  decide +kernel
theorem c1991tlr_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tlr.values = true := by
  decide +kernel
theorem c1991tl_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c1991tll c1991tlr (by decide +kernel) c1991tll_closed c1991tlr_closed
theorem c1991trl_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991trl.values = true := by
  decide +kernel
theorem c1991trr_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991trr.values = true := by
  decide +kernel
theorem c1991tr_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61683) c1991trl c1991trr (by decide +kernel) c1991trl_closed c1991trr_closed
theorem c1991t_closed : every (GhostNGram.checkLocal c1991M c1991S 2) c1991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1991tl c1991tr (by decide +kernel) c1991tl_closed c1991tr_closed
noncomputable def c1991 : VerifiedNonhalting4 := ⟨c1991M,
  GhostNGram.check_neverHalts c1991M c1991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1991t_closed)⟩
noncomputable def c1992M : Machine 4 := unpackMachine4 12268933577
noncomputable def c1992tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f0ff3c3f3300fcc3ff300f0c3fc30000c03030fc0c03330
noncomputable def c1992tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3f400fd3c3f40cfd0fff000f1fcfc3fff00cff00ff1
noncomputable def c1992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1008) c1992tll c1992tlr
noncomputable def c1992trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc333cccc00333c0cc0c330cff80ffe3fff4303e0f0f83ffe
noncomputable def c1992trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3c33cf3cf3c3fcf0fc3cf0cf0303c330f03c3cfccf
noncomputable def c1992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65331) c1992trl c1992trr
noncomputable def c1992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62461) c1992tl c1992tr
noncomputable def c1992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1992t⟩
theorem c1992tll_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tll.values = true := by
  decide +kernel
theorem c1992tlr_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tlr.values = true := by
  decide +kernel
theorem c1992tl_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1008) c1992tll c1992tlr (by decide +kernel) c1992tll_closed c1992tlr_closed
theorem c1992trl_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992trl.values = true := by
  decide +kernel
theorem c1992trr_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992trr.values = true := by
  decide +kernel
theorem c1992tr_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65331) c1992trl c1992trr (by decide +kernel) c1992trl_closed c1992trr_closed
theorem c1992t_closed : every (GhostNGram.checkLocal c1992M c1992S 2) c1992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62461) c1992tl c1992tr (by decide +kernel) c1992tl_closed c1992tr_closed
noncomputable def c1992 : VerifiedNonhalting4 := ⟨c1992M,
  GhostNGram.check_neverHalts c1992M c1992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1992t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
