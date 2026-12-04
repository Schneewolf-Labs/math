import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c1356M : Machine 4 := unpackMachine4 9670247477
noncomputable def c1356tlll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x92c760b39eb40024b000e48f950000201cea8568400008397b295a1000012001851e1c00000000000180048f1800000160c8d2530000007870000130611b1e1c
noncomputable def c1356tllr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x27c67c8e2c263442d3e35472f64c1048f481cec16708123d2397b059c20b4f8c0039d93049f19f000e61daf23496d15acca6e48d25b0747529b90b4f8d31cbd9304
noncomputable def c1356tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 161419378269876) c1356tlll c1356tllr
noncomputable def c1356tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x27c692003985e9900004b97b2909640091e760b35a9100247bd82cd6a4400000f60c236410000000000c28040091e003922a31000001d8308d904000121cea84259
noncomputable def c1356tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0x24780000c605800000001850e020000041846c380878c16000000e029f1a4b58b0a8b64b4f8d15acc72f92d3e3074751cbe64a61e000000e02
noncomputable def c1356tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 179133709511992025) c1356tlrl c1356tlrr
noncomputable def c1356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 179132217010840388) c1356tll c1356tlr
noncomputable def c1356trll : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x10560039d82a2002479d830921b80091ef60c2486e9f1a480001d31d84963e000073a4a000003d94848098000121c9152c3e00004c166b4b0fa33e76000074662
noncomputable def c1356trlr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0xb4f8d161517d26125a7b598e5ec684969e8ea397b1a2d3e30730bdf49a33e621d1c56b0a125a7b97b06333a7c692d66396cf69f1a4a3a8e5b3da33e6315ac56b0a
noncomputable def c1356trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 20664091857226958) c1356trll c1356trlr
noncomputable def c1356trrl : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 9 0x92c0039d507f0000042361c480c48f1800007242f8d25300001cc0fe4b6a6003a38b5200415d472f60caa4b6a68e2b58b3292da9b58ad62cc8000000c2871203
noncomputable def c1356trrr : GhostNGram.LocalTree 4 := unpackTree4 3 7 4 8 0x8d25b456b16153c0092d51cbd953f8d25b074716153e7c67c003a3a8ef00008397b0612be7c67c8e2b598c79f19f358ad6631c0092d31cbd953f
noncomputable def c1356trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 2206787011759) c1356trrl c1356trrr
noncomputable def c1356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 287466938270506) c1356trl c1356trr
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 7 31476228134) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 29 3 7 0x1d1d48ad66397b2a2b58a1d1c56b161238b09ec184760c272f60873b06a397b31cbd4751cb598e5ac56a8e2b57b0599d82cc39d50003a3001cec1846c0073000392000038006140000600000), (unpackWindows 12 3 7 0x125a7cf8d24b4f8d3e33e8d25b4692980092c0001000247891e300001200000), c1356t⟩
theorem c1356tlll_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlll.values = true := by
  decide +kernel
theorem c1356tllr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tllr.values = true := by
  decide +kernel
theorem c1356tll_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 161419378269876) c1356tlll c1356tllr (by decide +kernel) c1356tlll_closed c1356tllr_closed
theorem c1356tlrl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlrl.values = true := by
  decide +kernel
theorem c1356tlrr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlrr.values = true := by
  decide +kernel
theorem c1356tlr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 179133709511992025) c1356tlrl c1356tlrr (by decide +kernel) c1356tlrl_closed c1356tlrr_closed
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 179132217010840388) c1356tll c1356tlr (by decide +kernel) c1356tll_closed c1356tlr_closed
theorem c1356trll_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trll.values = true := by
  decide +kernel
theorem c1356trlr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trlr.values = true := by
  decide +kernel
theorem c1356trl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 20664091857226958) c1356trll c1356trlr (by decide +kernel) c1356trll_closed c1356trlr_closed
theorem c1356trrl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trrl.values = true := by
  decide +kernel
theorem c1356trrr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trrr.values = true := by
  decide +kernel
theorem c1356trr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 2206787011759) c1356trrl c1356trrr (by decide +kernel) c1356trrl_closed c1356trrr_closed
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 287466938270506) c1356trl c1356trr (by decide +kernel) c1356trl_closed c1356trr_closed
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 7 31476228134) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 22470247477
noncomputable def c1357tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fcfcff3c3fc0cff333fc00ff303fc000c0c03cf00f0c3fc
noncomputable def c1357tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc803f2c0fc8c3f23cfc7f3f1c03c433f1ccfc73032
noncomputable def c1357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1357tll c1357tlr
noncomputable def c1357trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3bcfce0ff3b3fce03f3b0fcecc338f0cefc338cfce
noncomputable def c1357trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03fcfff3fffccc0fff3fcc3ff303fcf0ff333fcf3ff3
noncomputable def c1357tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262094) c1357trl c1357trr
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1357t⟩
theorem c1357tll_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tll.values = true := by
  decide +kernel
theorem c1357tlr_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tlr.values = true := by
  decide +kernel
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1357tll c1357tlr (by decide +kernel) c1357tll_closed c1357tlr_closed
theorem c1357trl_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357trl.values = true := by
  decide +kernel
theorem c1357trr_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357trr.values = true := by
  decide +kernel
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262094) c1357trl c1357trr (by decide +kernel) c1357trl_closed c1357trr_closed
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 2) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 713543477
noncomputable def c1358tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f403f2c03c4003dc00f43031cc0c733fc000c033fcfcff000f1
noncomputable def c1358tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff3fffcc0ff3c3fcfcff3f0338f0cef0fc800cec033bf0ce
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1358t⟩
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tl.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358tr.values = true := by
  decide +kernel
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 2) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 713575477
noncomputable def c1359tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0fdf00f4c0fd003c40ffc0fff00ff13ffc00ff00ffc033f0000c0f0f03cfc033fc
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff380ff33cf38f0ce0cf383fce00fcbcffd0fff40ffdf0ff433fd33ff40ff2
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1359t⟩
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tl.values = true := by
  decide +kernel
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 2) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 713583477
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03f403fdf00f43ff13ffc4c0fd3cfc4f0f10cfc43ffc000c033fc003c40ff1
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffce03fcc0fce0cf38f3ce0ff3803f203fc8cffdf0ff40ffdf3ff4f0ce
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 21196647477
noncomputable def c1361tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc800f1c00c8f03230ff3c3fc000c3303c00ff033fc
noncomputable def c1361tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fff03cc0ff30c3fcf0cef003830cecc338c0f3
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1361t⟩
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tl.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361tr.values = true := by
  decide +kernel
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 2) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 1999847477
noncomputable def c1362tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fc003c433fcccff0f3fcc0ff0c3fc000c3003000ff3c3fc
noncomputable def c1362tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc833f2ccfc8f3f2c0fc8c3f2303c7c0f100fcbc3f2
noncomputable def c1362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c1362tll c1362tlr
noncomputable def c1362trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffcfcff30ffcf3ff303fcf0ff3cc338f0cefc338cff3
noncomputable def c1362trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c3fcfcff3cffcfc3f3ccfcf3003fc00f03f3fcfcf
noncomputable def c1362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262131) c1362trl c1362trr
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1362t⟩
theorem c1362tll_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362tll.values = true := by
  decide +kernel
theorem c1362tlr_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362tlr.values = true := by
  decide +kernel
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c1362tll c1362tlr (by decide +kernel) c1362tll_closed c1362tlr_closed
theorem c1362trl_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362trl.values = true := by
  decide +kernel
theorem c1362trr_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362trr.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262131) c1362trl c1362trr (by decide +kernel) c1362trl_closed c1362trr_closed
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 2) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 10959847477
noncomputable def c1363t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf003c30cf3c33800f303fccf03200fc833fc000c0303c003c4030e
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1363t⟩
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 2) c1363t.values = true := by
  decide +kernel
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 16079847477
noncomputable def c1364tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fc800cec03c403f2c0fc83031cc0c733fc000c033fcfcff000f1
noncomputable def c1364tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003ff00fcfff3fffcc003f03fcf0ff3f0338f0cefc33bcff3
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196814) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1364t⟩
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tl.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tr.values = true := by
  decide +kernel
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196814) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 22479847477
noncomputable def c1365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c33833ce00fc83ff13ffc40ff23cfc4f0f10cfc43ffc000c033fc003c40ff1
noncomputable def c1365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcffff3fffc3ff00ffcc3ff03fffc03f303fcffce03f383fce03fcfc0ff
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1365t⟩
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tl.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365tr.values = true := by
  decide +kernel
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 2) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 23759847477
noncomputable def c1366tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0ce3cf38f3f203fc8fff2003c4f0f2000c033fc0fff003f2
noncomputable def c1366tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc33ff03fffcffff03fc03ff3ff380ff3f00ffc3ff
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1366t⟩
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tl.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366tr.values = true := by
  decide +kernel
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 2) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 25039847477
noncomputable def c1367tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8d720000e0b35c80003824e6adbb73d2b9ab6edcf40000000ca04004b6edcdc4e6a03b73d131a8000cac00000000600004806589cae6a0003332b9a80edcf4
noncomputable def c1367tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b9d000099f0000dbb6e9c0000ca7483000176dd20d317000058fcd7276df4d809cddb7d360262000dc5b35c8007d36027276df4db35cddb7d36
noncomputable def c1367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414594) c1367tll c1367tlr
noncomputable def c1367trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4c6a001db9d39a80076e7ae7403b7b7d39d36ededfae74dbb7b7c09cb6edbd7cd72dbb6f5c09c80edbd7001276ddb1c09880edbd7cd7203b6f5d39d00ededf
noncomputable def c1367trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9cddbdaebcd7376f6baf35c8013aeb027276f6baf35c9dbdaeb001376ddb9d39addb76e7001276ddb9d39a9db76e7ae6a76ddb9eb9addb76e7
noncomputable def c1367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2996410808039) c1367trl c1367trr
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40936454843) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbb6e76ddb7680ed000e01940018000), (unpackWindows 8 3 5 0xcd7204e6b9aa7354c6a04c40048000), c1367t⟩
theorem c1367tll_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tll.values = true := by
  decide +kernel
theorem c1367tlr_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tlr.values = true := by
  decide +kernel
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414594) c1367tll c1367tlr (by decide +kernel) c1367tll_closed c1367tlr_closed
theorem c1367trl_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367trl.values = true := by
  decide +kernel
theorem c1367trr_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367trr.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2996410808039) c1367trl c1367trr (by decide +kernel) c1367trl_closed c1367trr_closed
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 2) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40936454843) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 8406247477
noncomputable def c1368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8ffc03c7c320cf0f3c00c033030f0cfc
noncomputable def c1368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3ffce0fccccff03bf0e0fc8ff2ffcbcce
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1368t⟩
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tl.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tr.values = true := by
  decide +kernel
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 10966247477
noncomputable def c1369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf203c7c32fcc8cfc00c0c3c3cf0ffc
noncomputable def c1369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcfff383f3333ff0effcbc0e0c3bcce
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1369t⟩
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  decide +kernel
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 21206247477
noncomputable def c1370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c8cf23ff00f10fc4f3c33f0c3c00c03f00cf03fc
noncomputable def c1370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcfffff383f333fcccef33bff20fc8ff2f038fce
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1370t⟩
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tl.values = true := by
  decide +kernel
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370tr.values = true := by
  decide +kernel
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 1) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 23766247477
noncomputable def c1371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c80f1f0cbf323cf0cfc00c033030f0ffc
noncomputable def c1371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffff383f333ffcceffcbc0efc383ce
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1371t⟩
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  decide +kernel
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 729455477
noncomputable def c1372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4ffc0cc40f1c3c33f000c3030ccc0cfc
noncomputable def c1372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfcce0f3bfce0fcbc0e3034f0d03cbf0e
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1372t⟩
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  decide +kernel
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 729503477
noncomputable def c1373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f33bfcef0380f20fcbf0e30340f10034ffc00c0cfc00c4f0d
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1373t⟩
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  decide +kernel
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 729511477
noncomputable def c1374t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f33bfcef0383f2003bf0e3c340f13034ffc00c0cfc00c40f2
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1374t⟩
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  decide +kernel
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 729543477
noncomputable def c1375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c3d33c7cf13fc4331fcc4ffc00c0cfcf0c40f1
noncomputable def c1375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce0fcfcce0f38fcef03bf0e3cf40f20fc8cce
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1375t⟩
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  decide +kernel
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 729575477
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d03c43f100f4cfc00c00f003f0ffc
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcceff38f0e0fc8c0ef03bf0e
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 729583477
noncomputable def c1377t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383f3fc383f2f03bcce3cf43f130f4ffc00c0cfc03c40fd
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1377t⟩
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  decide +kernel
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 729591477
noncomputable def c1378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f33bfcefc383f2f0380ce3cf40f130f4ffc00c0cfc0cc40f2
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1378t⟩
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  decide +kernel
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 8412647477
noncomputable def c1379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2fcc8032f0c8cf23ff0f3c33f0c3c00c03300cf00f1
noncomputable def c1379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c3f3ff380f3333cf0efc38c0effc800ef03bcce
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1379t⟩
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tl.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379tr.values = true := by
  decide +kernel
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 1) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 21212647477
noncomputable def c1380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2ffcbf3200cbc32f3c83fc3ff0f3c00c0c3c33f00f1
noncomputable def c1380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffc0f33f3bfce0fcff0e333830e303bc0e3c3bcce
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1380t⟩
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tl.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380tr.values = true := by
  decide +kernel
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 1) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 8415847477
noncomputable def c1381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc80f130c8cfc00c033000f0ffc
noncomputable def c1381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc0f3c3ffcef03bf0ef3383f3
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1381t⟩
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  decide +kernel
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 21215847477
noncomputable def c1382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e03c43f10fc8cfc00c00f003f0ffc
noncomputable def c1382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fffce3c3bf0ef3383f3
noncomputable def c1382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1382tl c1382tr
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1382t⟩
theorem c1382tl_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tl.values = true := by
  decide +kernel
theorem c1382tr_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382tr.values = true := by
  decide +kernel
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1382tl c1382tr (by decide +kernel) c1382tl_closed c1382tr_closed
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 2022247477
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c803f20c0c800f1c03c73032ccff3f03c0cff3003c000c0003cf00f3f3fc
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cffc33f00cffffcc00cff033f0ff3f3fcff0fef0fc8f0fe03fccfff3
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 2) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 8422247477
noncomputable def c1384tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x99e72eac40012e196670000672eba4026603bab11338e72e58c00000000600000672e1804ce20001630004806599c
noncomputable def c1384tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x267970e25800038653820266000e25a715800038200139cb9b3000000032810001970ca040000065382
noncomputable def c1384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1240655564) c1384tll c1384tlr
noncomputable def c1384trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4ceb9ce72ea715e739cba025b9ce72e933a9f39cba025a03e72ea7159f39cba025a7ce72e800b9f39cba
noncomputable def c1384trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x19ce5d7c09980f975702679ce5d5c0049f397370000329d20d338800772f4ce39ce5cbc004e739737
noncomputable def c1384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3195247802) c1384trl c1384trr
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1321373564090) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x339c9f3901f39cb8003b86500cb970c0018000), (unpackWindows 4 3 5 0x26699c40048000), c1384t⟩
theorem c1384tll_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384tll.values = true := by
  decide +kernel
theorem c1384tlr_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384tlr.values = true := by
  decide +kernel
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1240655564) c1384tll c1384tlr (by decide +kernel) c1384tll_closed c1384tlr_closed
theorem c1384trl_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384trl.values = true := by
  decide +kernel
theorem c1384trr_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384trr.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3195247802) c1384trl c1384trr (by decide +kernel) c1384trl_closed c1384trr_closed
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 2) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1321373564090) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 14822247477
noncomputable def c1385t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3fcf0fe03fccf0ff003c7f032000c3f03c0cff003f2
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1385t⟩
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 2) c1385t.values = true := by
  decide +kernel
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 21222247477
noncomputable def c1386t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fffc3fff0fe00fc8f0fe03fcff3fc003c433fc000c3f03c3cff3f032
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1386t⟩
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 2) c1386t.values = true := by
  decide +kernel
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 25062247477
noncomputable def c1387tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4b66dbd4cdf203b6f3137cb66dbcccdf2d9b6f30004806589c00000000601317800058ccdf2000227137c80edbcc
noncomputable def c1387tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x26f36cf2d809b9db3cb6be6e76cf2d809880037968bd60000e0af98800038200000194e0af9b8007cb6
noncomputable def c1387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1387tll c1387tlr
noncomputable def c1387trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x49db36df4df2001db1f37c80076c7001276cdb1d31780076af0000329d20c0004db54830000d9b6a9c09880ed9bf
noncomputable def c1387trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbe6ed9b679ef9b80ed9e7026ed9b679f37ccdb36dfcdf276cdb7c004cdb36df4df336cdb7c09b80ed9e7
noncomputable def c1387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1339121415903) c1387trl c1387trr
noncomputable def c1387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271638596790) c1387tl c1387tr
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9b6676cdb3680ed000e01940018000), (unpackWindows 8 3 5 0xcdf29be6f9b8137026298bc0048000), c1387t⟩
theorem c1387tll_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tll.values = true := by
  decide +kernel
theorem c1387tlr_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tlr.values = true := by
  decide +kernel
theorem c1387tl_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1387tll c1387tlr (by decide +kernel) c1387tll_closed c1387tlr_closed
theorem c1387trl_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387trl.values = true := by
  decide +kernel
theorem c1387trr_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387trr.values = true := by
  decide +kernel
theorem c1387tr_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1339121415903) c1387trl c1387trr (by decide +kernel) c1387trl_closed c1387trr_closed
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 2) c1387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271638596790) c1387tl c1387tr (by decide +kernel) c1387tl_closed c1387tr_closed
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 745503477
noncomputable def c1388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3037c0df3c7ff10037c31fcc4ffc00c0cfc00c40f1
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f333fbcfe3ff83f2f0fbfcdfc37ccd03cbf3e
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1388t⟩
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tl.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 745511477
noncomputable def c1389tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ff1f037ccdf0c40f100c0cfc3ff3cf1
noncomputable def c1389tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f3f8ffefffbf3e30fbc3e3cf8cfe
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1389t⟩
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tl.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389tr.values = true := by
  decide +kernel
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 1) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 745543477
noncomputable def c1390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff83f333f83f2f0fbcfef3f40f1f0f4ffc00c0cfcf0c7ffd
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1390t⟩
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  decide +kernel
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 745575477
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfcfefffbc3efff43f233fbc3df0c40f13ff003033f3cfcfff3cfd
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 745583477
noncomputable def c1392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc7c3d33f7c3100c0cfc3ff00f1
noncomputable def c1392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcfefffbc3e3ff7ffd0fc8cfe
noncomputable def c1392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1392tl c1392tr
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1392t⟩
theorem c1392tl_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tl.values = true := by
  decide +kernel
theorem c1392tr_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392tr.values = true := by
  decide +kernel
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1392tl c1392tr (by decide +kernel) c1392tl_closed c1392tr_closed
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 745591477
noncomputable def c1393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffbffe33f83f2f0fbcfef3f40f1f0f4ffc00c0cfcf0c7ffd
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1393t⟩
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  decide +kernel
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 8428647477
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf203c7c32fccbf3c33f033c00c03303cf0ffc
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf333fccf0f3fcfefffbc3e3fcbff2fcf83f3
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 21228647477
noncomputable def c1395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc3f333fcffe33fbcfefff83f203c7c323ff003033f03fcfff3c3e
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1395t⟩
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 1) c1395t.values = true := by
  decide +kernel
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 2031847477
noncomputable def c1396tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcff033fcccff3003c000c3c030000f3c03c
noncomputable def c1396tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc803f2c0fc83032c03c4f0f1fc3c73032
noncomputable def c1396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1396tll c1396tlr
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc33fc0cf3c33c00cffffcff00fc033fcff303fcf0ff33cffbf0fe0cffb33fefcff8fff3
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1396t⟩
theorem c1396tll_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tll.values = true := by
  decide +kernel
theorem c1396tlr_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tlr.values = true := by
  decide +kernel
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1396tll c1396tlr (by decide +kernel) c1396tll_closed c1396tlr_closed
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 2) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 8431847477
noncomputable def c1397tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fc0fff00f3c0fcf0ff3c3f0f0333c000c00f303c0f0f33c
noncomputable def c1397tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfcbfcf200fc833f23c3cbf0f2033c7f032ffcc8fcf2
noncomputable def c1397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1397tll c1397tlr
noncomputable def c1397trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3cfffe03fcff00f3c3f8fcfe0ffc8fff2fffc8f3fe
noncomputable def c1397trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3c0fcf0ff3cffcf0cf3cf3cffc33cfccfff33ff3cf
noncomputable def c1397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61647) c1397trl c1397trr
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1397t⟩
theorem c1397tll_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tll.values = true := by
  decide +kernel
theorem c1397tlr_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tlr.values = true := by
  decide +kernel
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1397tll c1397tlr (by decide +kernel) c1397tll_closed c1397tlr_closed
theorem c1397trl_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397trl.values = true := by
  decide +kernel
theorem c1397trr_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397trr.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61647) c1397trl c1397trr (by decide +kernel) c1397trl_closed c1397trr_closed
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 2) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 16111847477
noncomputable def c1398t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03f3c3fbf0fe03fcc00f1000c033fcfc0c403f2
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1398t⟩
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 2) c1398t.values = true := by
  decide +kernel
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 23791847477
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 3 2 3 7 0x3f03f3c3f80ff3003c400300cff003f2
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 2) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 25071847477
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff33c3f8f3fe3fff800f1000c033fc0fff003f2
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff03ffc3fff3fffcf3ff3c3fff0ff0cffff3ff
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 2) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 758247477
noncomputable def c1401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0fbcfefff80f100c0cfc3ff03f2
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1401t⟩
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  decide +kernel
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 761463477
noncomputable def c1402tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c400313cff3f3fcc00c7f0fc0cff330fc000c030fc3c3f333fc
noncomputable def c1402tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3cd003cb33cdfc33433cd3cf3430cdcc334c0cd30037c00df0334f0cd
noncomputable def c1402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196621) c1402tll c1402tlr
noncomputable def c1402trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303f330fcff0fefc0f8f0fe00fccc3f2f0fc803f2303cbc0f2c0fc8f03e
noncomputable def c1402trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fccf3f30cfcf33f3fcfcccff3
noncomputable def c1402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c1402trl c1402trr
noncomputable def c1402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1402tl c1402tr
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1402t⟩
theorem c1402tll_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tll.values = true := by
  decide +kernel
theorem c1402tlr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tlr.values = true := by
  decide +kernel
theorem c1402tl_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196621) c1402tll c1402tlr (by decide +kernel) c1402tll_closed c1402tlr_closed
theorem c1402trl_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trl.values = true := by
  decide +kernel
theorem c1402trr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402trr.values = true := by
  decide +kernel
theorem c1402tr_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c1402trl c1402trr (by decide +kernel) c1402trl_closed c1402trr_closed
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 2) c1402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1402tl c1402tr (by decide +kernel) c1402tl_closed c1402tr_closed
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
noncomputable def c1403M : Machine 4 := unpackMachine4 761471477
noncomputable def c1403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcd0fc4ff133340f100c0cfc3ff0cf1
noncomputable def c1403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf3fefffbcfec0fbc3ec3f83fe
noncomputable def c1403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1403tl c1403tr
noncomputable def c1403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1403t⟩
theorem c1403tl_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tl.values = true := by
  decide +kernel
theorem c1403tr_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403tr.values = true := by
  decide +kernel
theorem c1403t_closed : every (GhostNGram.checkLocal c1403M c1403S 1) c1403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1403tl c1403tr (by decide +kernel) c1403tl_closed c1403tr_closed
noncomputable def c1403 : VerifiedNonhalting4 := ⟨c1403M,
  GhostNGram.check_neverHalts c1403M c1403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1403t_closed)⟩
noncomputable def c1404M : Machine 4 := unpackMachine4 761503477
noncomputable def c1404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f3fbffef0f80f20fcbf3e33340f10c34ffc00c0cfc00c4fcd
noncomputable def c1404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1404t⟩
theorem c1404t_closed : every (GhostNGram.checkLocal c1404M c1404S 1) c1404t.values = true := by
  decide +kernel
noncomputable def c1404 : VerifiedNonhalting4 := ⟨c1404M,
  GhostNGram.check_neverHalts c1404M c1404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1404t_closed)⟩
noncomputable def c1405M : Machine 4 := unpackMachine4 761511477
noncomputable def c1405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcff3ef0f833ef3f8ccd3f34ffc00c0cfc03c43f2
noncomputable def c1405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1405t⟩
theorem c1405t_closed : every (GhostNGram.checkLocal c1405M c1405S 1) c1405t.values = true := by
  decide +kernel
noncomputable def c1405 : VerifiedNonhalting4 := ⟨c1405M,
  GhostNGram.check_neverHalts c1405M c1405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1405t_closed)⟩
noncomputable def c1406M : Machine 4 := unpackMachine4 761543477
noncomputable def c1406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c0cfc3ff00f1
noncomputable def c1406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfcfefffbc3e3ff7ffd0fc8cfe
noncomputable def c1406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1406tl c1406tr
noncomputable def c1406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1406t⟩
theorem c1406tl_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tl.values = true := by
  decide +kernel
theorem c1406tr_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406tr.values = true := by
  decide +kernel
theorem c1406t_closed : every (GhostNGram.checkLocal c1406M c1406S 1) c1406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1406tl c1406tr (by decide +kernel) c1406tl_closed c1406tr_closed
noncomputable def c1406 : VerifiedNonhalting4 := ⟨c1406M,
  GhostNGram.check_neverHalts c1406M c1406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1406t_closed)⟩
noncomputable def c1407M : Machine 4 := unpackMachine4 761551477
noncomputable def c1407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcc3f2f0fbcfe03c4cfd00c0cfc3ff0ffd
noncomputable def c1407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1407t⟩
theorem c1407t_closed : every (GhostNGram.checkLocal c1407M c1407S 1) c1407t.values = true := by
  decide +kernel
noncomputable def c1407 : VerifiedNonhalting4 := ⟨c1407M,
  GhostNGram.check_neverHalts c1407M c1407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1407t_closed)⟩
noncomputable def c1408M : Machine 4 := unpackMachine4 761575477
noncomputable def c1408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc43fc00c03f033f0ffc
noncomputable def c1408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefff8cfe3ff43f2f0fbcfe
noncomputable def c1408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1408tl c1408tr
noncomputable def c1408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1408t⟩
theorem c1408tl_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tl.values = true := by
  decide +kernel
theorem c1408tr_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408tr.values = true := by
  decide +kernel
theorem c1408t_closed : every (GhostNGram.checkLocal c1408M c1408S 1) c1408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1408tl c1408tr (by decide +kernel) c1408tl_closed c1408tr_closed
noncomputable def c1408 : VerifiedNonhalting4 := ⟨c1408M,
  GhostNGram.check_neverHalts c1408M c1408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1408t_closed)⟩
noncomputable def c1409M : Machine 4 := unpackMachine4 761583477
noncomputable def c1409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcfc3e3ff43f2f3f83f133f4ffc00c0cfc03c43fd
noncomputable def c1409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1409t⟩
theorem c1409t_closed : every (GhostNGram.checkLocal c1409M c1409S 1) c1409t.values = true := by
  decide +kernel
noncomputable def c1409 : VerifiedNonhalting4 := ⟨c1409M,
  GhostNGram.check_neverHalts c1409M c1409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1409t_closed)⟩
noncomputable def c1410M : Machine 4 := unpackMachine4 761591477
noncomputable def c1410t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffe0fcfcfe0fcbc3e0ff83f133f4ffc00c0cfc03c4ffd
noncomputable def c1410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1410t⟩
theorem c1410t_closed : every (GhostNGram.checkLocal c1410M c1410S 1) c1410t.values = true := by
  decide +kernel
noncomputable def c1410 : VerifiedNonhalting4 := ⟨c1410M,
  GhostNGram.check_neverHalts c1410M c1410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1410t_closed)⟩
noncomputable def c1411M : Machine 4 := unpackMachine4 764647477
noncomputable def c1411t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83f3f3f83fe3ff83f2f0f8ffc00c0cfc03c4cfe
noncomputable def c1411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1411t⟩
theorem c1411t_closed : every (GhostNGram.checkLocal c1411M c1411S 1) c1411t.values = true := by
  decide +kernel
noncomputable def c1411 : VerifiedNonhalting4 := ⟨c1411M,
  GhostNGram.check_neverHalts c1411M c1411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1411t_closed)⟩
noncomputable def c1412M : Machine 4 := unpackMachine4 8447847477
noncomputable def c1412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f133c8cfc00c03300cf0ffc
noncomputable def c1412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cccf0f3fffef0fbf3ef3f83f3
noncomputable def c1412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1412tl c1412tr
noncomputable def c1412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1412t⟩
theorem c1412tl_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tl.values = true := by
  decide +kernel
theorem c1412tr_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412tr.values = true := by
  decide +kernel
theorem c1412t_closed : every (GhostNGram.checkLocal c1412M c1412S 1) c1412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1412tl c1412tr (by decide +kernel) c1412tl_closed c1412tr_closed
noncomputable def c1412 : VerifiedNonhalting4 := ⟨c1412M,
  GhostNGram.check_neverHalts c1412M c1412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1412t_closed)⟩
noncomputable def c1413M : Machine 4 := unpackMachine4 21247847477
noncomputable def c1413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f10fc43fc00c03f033f0ffc
noncomputable def c1413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0fffffe33fbcfe3ff83f3
noncomputable def c1413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1413tl c1413tr
noncomputable def c1413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1413t⟩
theorem c1413tl_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tl.values = true := by
  decide +kernel
theorem c1413tr_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413tr.values = true := by
  decide +kernel
theorem c1413t_closed : every (GhostNGram.checkLocal c1413M c1413S 1) c1413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1413tl c1413tr (by decide +kernel) c1413tl_closed c1413tr_closed
noncomputable def c1413 : VerifiedNonhalting4 := ⟨c1413M,
  GhostNGram.check_neverHalts c1413M c1413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1413t_closed)⟩
noncomputable def c1414M : Machine 4 := unpackMachine4 1987055497
noncomputable def c1414t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccf0cfcc33403f2cc0cc33fc003c4c03c000c0f030f00f030cd
noncomputable def c1414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1414t⟩
theorem c1414t_closed : every (GhostNGram.checkLocal c1414M c1414S 2) c1414t.values = true := by
  decide +kernel
noncomputable def c1414 : VerifiedNonhalting4 := ⟨c1414M,
  GhostNGram.check_neverHalts c1414M c1414S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1414t_closed)⟩
noncomputable def c1415M : Machine 4 := unpackMachine4 1987079497
noncomputable def c1415tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccff0f3fc30ff3c3fc0cff3c03c00ff0f030000c30030300f303fc
noncomputable def c1415tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f20cfc803f2c0fc8c3f2f03c430cd003c700f1303c730cd
noncomputable def c1415tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c1415tll c1415tlr
noncomputable def c1415trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffccc00f0ffcf3ff33ffcf0ff333fcf30333cfcbf3f203fcfcff3
noncomputable def c1415trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcffff3fcfcf0ff3f3fcf03f3f0fcfcc33cf0cffc33ccfcf
noncomputable def c1415tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12495) c1415trl c1415trr
noncomputable def c1415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c1415tl c1415tr
noncomputable def c1415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1415t⟩
theorem c1415tll_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tll.values = true := by
  decide +kernel
theorem c1415tlr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tlr.values = true := by
  decide +kernel
theorem c1415tl_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c1415tll c1415tlr (by decide +kernel) c1415tll_closed c1415tlr_closed
theorem c1415trl_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415trl.values = true := by
  decide +kernel
theorem c1415trr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415trr.values = true := by
  decide +kernel
theorem c1415tr_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12495) c1415trl c1415trr (by decide +kernel) c1415trl_closed c1415trr_closed
theorem c1415t_closed : every (GhostNGram.checkLocal c1415M c1415S 2) c1415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c1415tl c1415tr (by decide +kernel) c1415tl_closed c1415tr_closed
noncomputable def c1415 : VerifiedNonhalting4 := ⟨c1415M,
  GhostNGram.check_neverHalts c1415M c1415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1415t_closed)⟩
noncomputable def c1416M : Machine 4 := unpackMachine4 1987095497
noncomputable def c1416tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33c0cff3333cf0cf0333c3ccf0f03cfc0f3f030000c0f030f00f0033c
noncomputable def c1416tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33c33cf0f30c3cf30f3fc3cc03f2cc0ccf0cd0c33730cdfc337f033
noncomputable def c1416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1416tl c1416tr
noncomputable def c1416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1416t⟩
theorem c1416tl_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tl.values = true := by
  decide +kernel
theorem c1416tr_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416tr.values = true := by
  decide +kernel
theorem c1416t_closed : every (GhostNGram.checkLocal c1416M c1416S 2) c1416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1416tl c1416tr (by decide +kernel) c1416tl_closed c1416tr_closed
noncomputable def c1416 : VerifiedNonhalting4 := ⟨c1416M,
  GhostNGram.check_neverHalts c1416M c1416S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1416t_closed)⟩
noncomputable def c1417M : Machine 4 := unpackMachine4 1987135497
noncomputable def c1417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c7f03c0cff3c03c000c0f030fc0c0f03c
noncomputable def c1417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33ff03303fcc03f2cc3f4f0fdfc3f73033
noncomputable def c1417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1417tl c1417tr
noncomputable def c1417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c1417t⟩
theorem c1417tl_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tl.values = true := by
  decide +kernel
theorem c1417tr_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417tr.values = true := by
  decide +kernel
theorem c1417t_closed : every (GhostNGram.checkLocal c1417M c1417S 2) c1417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1417tl c1417tr (by decide +kernel) c1417tl_closed c1417tr_closed
noncomputable def c1417 : VerifiedNonhalting4 := ⟨c1417M,
  GhostNGram.check_neverHalts c1417M c1417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1417t_closed)⟩
noncomputable def c1418M : Machine 4 := unpackMachine4 1987175497
noncomputable def c1418tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0c3fcf0ff3c03c000c0f030300f003fc
noncomputable def c1418tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33c30cfcc33f30330c3f730fd00fc80ff3
noncomputable def c1418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1418tl c1418tr
noncomputable def c1418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c1418t⟩
theorem c1418tl_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tl.values = true := by
  decide +kernel
theorem c1418tr_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418tr.values = true := by
  decide +kernel
theorem c1418t_closed : every (GhostNGram.checkLocal c1418M c1418S 2) c1418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1418tl c1418tr (by decide +kernel) c1418tl_closed c1418tr_closed
noncomputable def c1418 : VerifiedNonhalting4 := ⟨c1418M,
  GhostNGram.check_neverHalts c1418M c1418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1418t_closed)⟩
noncomputable def c1419M : Machine 4 := unpackMachine4 3267055497
noncomputable def c1419tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff303c00c3c3000f00fc
noncomputable def c1419tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf33700dc0c40f1c3c40cd
noncomputable def c1419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1419tll c1419tlr
noncomputable def c1419trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3ffc8c330fcf3f233cbcf20fc8ff2
noncomputable def c1419trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccfffccc0ff03fccf
noncomputable def c1419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c1419trl c1419trr
noncomputable def c1419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c1419tl c1419tr
noncomputable def c1419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1419t⟩
theorem c1419tll_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tll.values = true := by
  decide +kernel
theorem c1419tlr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tlr.values = true := by
  decide +kernel
theorem c1419tl_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1419tll c1419tlr (by decide +kernel) c1419tll_closed c1419tlr_closed
theorem c1419trl_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419trl.values = true := by
  decide +kernel
theorem c1419trr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419trr.values = true := by
  decide +kernel
theorem c1419tr_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c1419trl c1419trr (by decide +kernel) c1419trl_closed c1419trr_closed
theorem c1419t_closed : every (GhostNGram.checkLocal c1419M c1419S 1) c1419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c1419tl c1419tr (by decide +kernel) c1419tl_closed c1419tr_closed
noncomputable def c1419 : VerifiedNonhalting4 := ⟨c1419M,
  GhostNGram.check_neverHalts c1419M c1419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1419t_closed)⟩
noncomputable def c1420M : Machine 4 := unpackMachine4 3267095497
noncomputable def c1420tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf3f3cffc3c3c0cf0f30fcc3c3000c0c300cc3cf0
noncomputable def c1420tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330d03370f1cfc700dc0c7331f3f0ffcfff00f1
noncomputable def c1420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1420tll c1420tlr
noncomputable def c1420trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffcbc33f3c83f23fc8fcdff343cd3337ccdcf34cf2
noncomputable def c1420trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ff0ff33c3cf3fcfff333cfcf30fcfc0f
noncomputable def c1420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c1420trl c1420trr
noncomputable def c1420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1420tl c1420tr
noncomputable def c1420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1420t⟩
theorem c1420tll_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tll.values = true := by
  decide +kernel
theorem c1420tlr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tlr.values = true := by
  decide +kernel
theorem c1420tl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1420tll c1420tlr (by decide +kernel) c1420tll_closed c1420tlr_closed
theorem c1420trl_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420trl.values = true := by
  decide +kernel
theorem c1420trr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420trr.values = true := by
  decide +kernel
theorem c1420tr_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c1420trl c1420trr (by decide +kernel) c1420trl_closed c1420trr_closed
theorem c1420t_closed : every (GhostNGram.checkLocal c1420M c1420S 1) c1420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1420tl c1420tr (by decide +kernel) c1420tl_closed c1420tr_closed
noncomputable def c1420 : VerifiedNonhalting4 := ⟨c1420M,
  GhostNGram.check_neverHalts c1420M c1420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1420t_closed)⟩
noncomputable def c1421M : Machine 4 := unpackMachine4 3267151497
noncomputable def c1421tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc0c803f2c00f7c03d0c0c800f1c03c733fc000c033fcfcff0003d
noncomputable def c1421tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c00cfc033fc0cff3fccfff3f0fc80ff3c3fcffff3
noncomputable def c1421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1421tl c1421tr
noncomputable def c1421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1421t⟩
theorem c1421tl_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tl.values = true := by
  decide +kernel
theorem c1421tr_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421tr.values = true := by
  decide +kernel
theorem c1421t_closed : every (GhostNGram.checkLocal c1421M c1421S 2) c1421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1421tl c1421tr (by decide +kernel) c1421tl_closed c1421tr_closed
noncomputable def c1421 : VerifiedNonhalting4 := ⟨c1421M,
  GhostNGram.check_neverHalts c1421M c1421S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1421t_closed)⟩
noncomputable def c1422M : Machine 4 := unpackMachine4 3267175497
noncomputable def c1422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd0fc703dc0c4ffcfff00f133f0ff0ffc3cf000c0cf00fc03fc
noncomputable def c1422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fc0f333c3cf0fc8cf2f3c8ffd0ff73fdfff43f3
noncomputable def c1422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1422tl c1422tr
noncomputable def c1422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1422t⟩
theorem c1422tl_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tl.values = true := by
  decide +kernel
theorem c1422tr_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422tr.values = true := by
  decide +kernel
theorem c1422t_closed : every (GhostNGram.checkLocal c1422M c1422S 1) c1422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1422tl c1422tr (by decide +kernel) c1422tl_closed c1422tr_closed
noncomputable def c1422 : VerifiedNonhalting4 := ⟨c1422M,
  GhostNGram.check_neverHalts c1422M c1422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1422t_closed)⟩
noncomputable def c1423M : Machine 4 := unpackMachine4 3267191497
noncomputable def c1423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40fdc3f43fdc0c40f100c0cfc3ff303d
noncomputable def c1423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcfffc83f3f3c83f23fcbc0f
noncomputable def c1423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1423tl c1423tr
noncomputable def c1423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1423t⟩
theorem c1423tl_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tl.values = true := by
  decide +kernel
theorem c1423tr_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423tr.values = true := by
  decide +kernel
theorem c1423t_closed : every (GhostNGram.checkLocal c1423M c1423S 1) c1423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1423tl c1423tr (by decide +kernel) c1423tl_closed c1423tr_closed
noncomputable def c1423 : VerifiedNonhalting4 := ⟨c1423M,
  GhostNGram.check_neverHalts c1423M c1423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1423t_closed)⟩
noncomputable def c1424M : Machine 4 := unpackMachine4 4588647497
noncomputable def c1424tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0fc8003ecc0c803f2c0fc800f1c03c733fc000c033fcfcff03032
noncomputable def c1424tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0cffc33c00cfc033fc0cff3fccfff3f00f80ff3c3fcffff3
noncomputable def c1424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196670) c1424tl c1424tr
noncomputable def c1424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1424t⟩
theorem c1424tl_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tl.values = true := by
  decide +kernel
theorem c1424tr_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424tr.values = true := by
  decide +kernel
theorem c1424t_closed : every (GhostNGram.checkLocal c1424M c1424S 2) c1424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196670) c1424tl c1424tr (by decide +kernel) c1424tl_closed c1424tr_closed
noncomputable def c1424 : VerifiedNonhalting4 := ⟨c1424M,
  GhostNGram.check_neverHalts c1424M c1424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1424t_closed)⟩
noncomputable def c1425M : Machine 4 := unpackMachine4 4604647497
noncomputable def c1425tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03e303f83ff23cfc80ff23ffc8f0f200fc83ffc000c033fc003c433f2
noncomputable def c1425tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcf3ff3cf3cf3c33c33cf03f3ccffef3ffbc3fe00ff8c3fe03ff80ff3
noncomputable def c1425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c1425tl c1425tr
noncomputable def c1425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1425t⟩
theorem c1425tl_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tl.values = true := by
  decide +kernel
theorem c1425tr_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425tr.values = true := by
  decide +kernel
theorem c1425t_closed : every (GhostNGram.checkLocal c1425M c1425S 2) c1425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c1425tl c1425tr (by decide +kernel) c1425tl_closed c1425tr_closed
noncomputable def c1425 : VerifiedNonhalting4 := ⟨c1425M,
  GhostNGram.check_neverHalts c1425M c1425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1425t_closed)⟩
noncomputable def c1426M : Machine 4 := unpackMachine4 5827183497
noncomputable def c1426tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3f100fc703f1003c4fffcffff300f10fff0f3fcfcff033fc000c03030ccff33ffc
noncomputable def c1426tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333ffcbfff20ffc8cff2f3fcb3ff203fc8c3f2f0fc803f2003f700fdc0fcb0ff2
noncomputable def c1426tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246769) c1426tll c1426tlr
noncomputable def c1426trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0cfc033fc0cff003c000fc003c00cf3ffcc3ff3cffcccff303fcf0ff3f3fcffff3
noncomputable def c1426trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff3fffcf0ff3ccfcff3f3f3fcf03f3cf3cffcf3cc3cf00f3f03cff0f3f0fcf
noncomputable def c1426tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258255) c1426trl c1426trr
noncomputable def c1426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c1426tl c1426tr
noncomputable def c1426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1426t⟩
theorem c1426tll_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tll.values = true := by
  decide +kernel
theorem c1426tlr_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tlr.values = true := by
  decide +kernel
theorem c1426tl_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246769) c1426tll c1426tlr (by decide +kernel) c1426tll_closed c1426tlr_closed
theorem c1426trl_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426trl.values = true := by
  decide +kernel
theorem c1426trr_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426trr.values = true := by
  decide +kernel
theorem c1426tr_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258255) c1426trl c1426trr (by decide +kernel) c1426trl_closed c1426trr_closed
theorem c1426t_closed : every (GhostNGram.checkLocal c1426M c1426S 2) c1426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c1426tl c1426tr (by decide +kernel) c1426tl_closed c1426tr_closed
noncomputable def c1426 : VerifiedNonhalting4 := ⟨c1426M,
  GhostNGram.check_neverHalts c1426M c1426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1426t_closed)⟩
noncomputable def c1427M : Machine 4 := unpackMachine4 5827191497
noncomputable def c1427tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fcbff20fc80fdc3f73f203c4ffcfff0cfc00c0c30f3f30f1
noncomputable def c1427tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f3f0cff33f3cff03c00fc03cff30fcf3f3ffcc0cf
noncomputable def c1427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1427tl c1427tr
noncomputable def c1427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1427t⟩
theorem c1427tl_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tl.values = true := by
  decide +kernel
theorem c1427tr_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427tr.values = true := by
  decide +kernel
theorem c1427t_closed : every (GhostNGram.checkLocal c1427M c1427S 1) c1427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1427tl c1427tr (by decide +kernel) c1427tl_closed c1427tr_closed
noncomputable def c1427 : VerifiedNonhalting4 := ⟨c1427M,
  GhostNGram.check_neverHalts c1427M c1427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1427t_closed)⟩
noncomputable def c1428M : Machine 4 := unpackMachine4 8387063497
noncomputable def c1428tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf003433fcc00c400f1fc0f0333c000c3f0303c0f3f0fc
noncomputable def c1428tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c33ff3f303fcff00ffc0ccf0f3fc337c0f200fc8f3f3
noncomputable def c1428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1428tl c1428tr
noncomputable def c1428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c1428t⟩
theorem c1428tl_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428tl.values = true := by
  decide +kernel
theorem c1428tr_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428tr.values = true := by
  decide +kernel
theorem c1428t_closed : every (GhostNGram.checkLocal c1428M c1428S 2) c1428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1428tl c1428tr (by decide +kernel) c1428tl_closed c1428tr_closed
noncomputable def c1428 : VerifiedNonhalting4 := ⟨c1428M,
  GhostNGram.check_neverHalts c1428M c1428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1428t_closed)⟩
noncomputable def c1429M : Machine 4 := unpackMachine4 8387079497
noncomputable def c1429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f133f3cfc3ff3c3c3cf3c3000c0c3030f3f3c
noncomputable def c1429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf003f00ff03fcf30fcc3f23337ccdf0cfff3
noncomputable def c1429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1429tl c1429tr
noncomputable def c1429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1429t⟩
theorem c1429tl_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tl.values = true := by
  decide +kernel
theorem c1429tr_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429tr.values = true := by
  decide +kernel
theorem c1429t_closed : every (GhostNGram.checkLocal c1429M c1429S 1) c1429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1429tl c1429tr (by decide +kernel) c1429tl_closed c1429tr_closed
noncomputable def c1429 : VerifiedNonhalting4 := ⟨c1429M,
  GhostNGram.check_neverHalts c1429M c1429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1429t_closed)⟩
noncomputable def c1430M : Machine 4 := unpackMachine4 8387095497
noncomputable def c1430tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff00f133f3cfc3ff033c3cf0c3c00c3c30f0f3f3c
noncomputable def c1430tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3cff3ffcfc0f33cfcf3f3343f2f0cc3f3
noncomputable def c1430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1430tl c1430tr
noncomputable def c1430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1430t⟩
theorem c1430tl_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tl.values = true := by
  decide +kernel
theorem c1430tr_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430tr.values = true := by
  decide +kernel
theorem c1430t_closed : every (GhostNGram.checkLocal c1430M c1430S 1) c1430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1430tl c1430tr (by decide +kernel) c1430tl_closed c1430tr_closed
noncomputable def c1430 : VerifiedNonhalting4 := ⟨c1430M,
  GhostNGram.check_neverHalts c1430M c1430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1430t_closed)⟩
noncomputable def c1431M : Machine 4 := unpackMachine4 8387103497
noncomputable def c1431tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3c30f3c3c3cf3cf000c3c30fcc3ff0
noncomputable def c1431tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3034031f3f0ffcfff00f1
noncomputable def c1431tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1431tll c1431tlr
noncomputable def c1431trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcbfcd03cbccd3c37f0d3334fcd
noncomputable def c1431trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff3fccfcf30fcfc0f
noncomputable def c1431tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1431trl c1431trr
noncomputable def c1431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c1431tl c1431tr
noncomputable def c1431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1431t⟩
theorem c1431tll_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tll.values = true := by
  decide +kernel
theorem c1431tlr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tlr.values = true := by
  decide +kernel
theorem c1431tl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1431tll c1431tlr (by decide +kernel) c1431tll_closed c1431tlr_closed
theorem c1431trl_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431trl.values = true := by
  decide +kernel
theorem c1431trr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431trr.values = true := by
  decide +kernel
theorem c1431tr_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1431trl c1431trr (by decide +kernel) c1431trl_closed c1431trr_closed
theorem c1431t_closed : every (GhostNGram.checkLocal c1431M c1431S 1) c1431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c1431tl c1431tr (by decide +kernel) c1431tl_closed c1431tr_closed
noncomputable def c1431 : VerifiedNonhalting4 := ⟨c1431M,
  GhostNGram.check_neverHalts c1431M c1431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1431t_closed)⟩
noncomputable def c1432M : Machine 4 := unpackMachine4 8387119497
noncomputable def c1432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3337ffc03c7cfcfcf0cfc3ff3c3c00f0c3cf3c0030f0c3f30ffc0f3c
noncomputable def c1432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33c30fffcfc0f3c3fcf33ccff3330ccfcdff343f2f0cc3f3
noncomputable def c1432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1432tl c1432tr
noncomputable def c1432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1432t⟩
theorem c1432tl_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tl.values = true := by
  decide +kernel
theorem c1432tr_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432tr.values = true := by
  decide +kernel
theorem c1432t_closed : every (GhostNGram.checkLocal c1432M c1432S 1) c1432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1432tl c1432tr (by decide +kernel) c1432tl_closed c1432tr_closed
noncomputable def c1432 : VerifiedNonhalting4 := ⟨c1432M,
  GhostNGram.check_neverHalts c1432M c1432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1432t_closed)⟩
noncomputable def c1433M : Machine 4 := unpackMachine4 8387175497
noncomputable def c1433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c43fc33f3cfc3ff033c3cf0c3c00c3c30f0f3f3c
noncomputable def c1433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccfffcfc0ff33fcf30fcfc33f3f43f233ccff3
noncomputable def c1433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1433tl c1433tr
noncomputable def c1433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1433t⟩
theorem c1433tl_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tl.values = true := by
  decide +kernel
theorem c1433tr_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433tr.values = true := by
  decide +kernel
theorem c1433t_closed : every (GhostNGram.checkLocal c1433M c1433S 1) c1433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1433tl c1433tr (by decide +kernel) c1433tl_closed c1433tr_closed
noncomputable def c1433 : VerifiedNonhalting4 := ⟨c1433M,
  GhostNGram.check_neverHalts c1433M c1433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1433t_closed)⟩
noncomputable def c1434M : Machine 4 := unpackMachine4 8387183497
noncomputable def c1434tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f1f3f0ffcfff0f3cfcf0c3c00c3c30f0f0cfc
noncomputable def c1434tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf0fcfff3f03c3f2f0ccffdf3f43fdfff7cf3
noncomputable def c1434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1434tl c1434tr
noncomputable def c1434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1434t⟩
theorem c1434tl_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tl.values = true := by
  decide +kernel
theorem c1434tr_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434tr.values = true := by
  decide +kernel
theorem c1434t_closed : every (GhostNGram.checkLocal c1434M c1434S 1) c1434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1434tl c1434tr (by decide +kernel) c1434tl_closed c1434tr_closed
noncomputable def c1434 : VerifiedNonhalting4 := ⟨c1434M,
  GhostNGram.check_neverHalts c1434M c1434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1434t_closed)⟩
noncomputable def c1435M : Machine 4 := unpackMachine4 8387199497
noncomputable def c1435tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f3ff030f3f3000c3c300cc3cf0
noncomputable def c1435tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7ffc03c7cfc3cf3f3c33f0ffc
noncomputable def c1435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c1435tll c1435tlr
noncomputable def c1435tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3ff0fffcfc0ff33c3f333cfcf3f0ccffdfff43f2fcccff3
noncomputable def c1435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1435tl c1435tr
noncomputable def c1435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1435t⟩
theorem c1435tll_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tll.values = true := by
  decide +kernel
theorem c1435tlr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tlr.values = true := by
  decide +kernel
theorem c1435tl_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c1435tll c1435tlr (by decide +kernel) c1435tll_closed c1435tlr_closed
theorem c1435tr_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435tr.values = true := by
  decide +kernel
theorem c1435t_closed : every (GhostNGram.checkLocal c1435M c1435S 1) c1435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1435tl c1435tr (by decide +kernel) c1435tl_closed c1435tr_closed
noncomputable def c1435 : VerifiedNonhalting4 := ⟨c1435M,
  GhostNGram.check_neverHalts c1435M c1435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1435t_closed)⟩
noncomputable def c1436M : Machine 4 := unpackMachine4 9667063497
noncomputable def c1436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30340f1c3c73f1c0c433100c0cfc3ff3331
noncomputable def c1436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3ff0ff33c3cf3fc83f303c8cf20fcbc0f
noncomputable def c1436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1436tl c1436tr
noncomputable def c1436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1436t⟩
theorem c1436tl_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tl.values = true := by
  decide +kernel
theorem c1436tr_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436tr.values = true := by
  decide +kernel
theorem c1436t_closed : every (GhostNGram.checkLocal c1436M c1436S 1) c1436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1436tl c1436tr (by decide +kernel) c1436tl_closed c1436tr_closed
noncomputable def c1436 : VerifiedNonhalting4 := ⟨c1436M,
  GhostNGram.check_neverHalts c1436M c1436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1436t_closed)⟩
noncomputable def c1437M : Machine 4 := unpackMachine4 9667095497
noncomputable def c1437tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00f0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c1437tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0d03c4c0df034ffcfcf0cfcf3f3ffc
noncomputable def c1437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c1437tll c1437tlr
noncomputable def c1437trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3330cfc333ccffcd3337ccd3f343f2
noncomputable def c1437trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff3f3cc3f33fcfc0f
noncomputable def c1437tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1437trl c1437trr
noncomputable def c1437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c1437tl c1437tr
noncomputable def c1437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1437t⟩
theorem c1437tll_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tll.values = true := by
  decide +kernel
theorem c1437tlr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tlr.values = true := by
  decide +kernel
theorem c1437tl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c1437tll c1437tlr (by decide +kernel) c1437tll_closed c1437tlr_closed
theorem c1437trl_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437trl.values = true := by
  decide +kernel
theorem c1437trr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437trr.values = true := by
  decide +kernel
theorem c1437tr_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1437trl c1437trr (by decide +kernel) c1437trl_closed c1437trr_closed
theorem c1437t_closed : every (GhostNGram.checkLocal c1437M c1437S 1) c1437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c1437tl c1437tr (by decide +kernel) c1437tl_closed c1437tr_closed
noncomputable def c1437 : VerifiedNonhalting4 := ⟨c1437M,
  GhostNGram.check_neverHalts c1437M c1437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1437t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
