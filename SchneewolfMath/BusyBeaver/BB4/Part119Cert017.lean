import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part119
noncomputable def c1350M : Machine 4 := unpackMachine4 2348161397
noncomputable def c1350tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc628001d72004a00ed5c8c268001d72098a00075c84e28001d7213848007944c612001e5100020007924000000006000001e4f1802612001e5130988007944
noncomputable def c1350tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x876af1440448000382263003af14538c00ebc51c63003af14718480ebc51013003af14498480ebc510000000c80400049e32014e1203af14709c00ebc51
noncomputable def c1350tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18388801884) c1350tll c1350tlr
noncomputable def c1350trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x13003b52b898480078b62630001d2b938c00074aec630001d2bb184800089ec26200022780021e4f48e4c620000e08002000048e4e12000227b09c00074ae
noncomputable def c1350trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x138480f2a47c61203ca91f18c00f2a27000876ca89c98480f2a47c27003ca89c98c00f2a27226e001db2800000f2793013003ca89d38c00f2a27
noncomputable def c1350tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18388822974) c1350trl c1350trr
noncomputable def c1350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3339471291266) c1350tl c1350tr
noncomputable def c1350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf23c9e03b40038000), (unpackWindows 12 3 5 0xc6309c6098c6138013184c7184a709261202240020000), c1350t⟩
theorem c1350tll_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tll.values = true := by
  decide +kernel
theorem c1350tlr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tlr.values = true := by
  decide +kernel
theorem c1350tl_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18388801884) c1350tll c1350tlr (by decide +kernel) c1350tll_closed c1350tlr_closed
theorem c1350trl_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350trl.values = true := by
  decide +kernel
theorem c1350trr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350trr.values = true := by
  decide +kernel
theorem c1350tr_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18388822974) c1350trl c1350trr (by decide +kernel) c1350trl_closed c1350trr_closed
theorem c1350t_closed : every (GhostNGram.checkLocal c1350M c1350S 2) c1350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3339471291266) c1350tl c1350tr (by decide +kernel) c1350tl_closed c1350tr_closed
noncomputable def c1350 : VerifiedNonhalting4 := ⟨c1350M,
  GhostNGram.check_neverHalts c1350M c1350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1350t_closed)⟩
noncomputable def c1351M : Machine 4 := unpackMachine4 3628161397
noncomputable def c1351tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x11203b69915671e91dd8759c7a477600071e91dd855947a47761d651e91dd8259c7a477600021e91dd87594001e932ca98007a4c2594001e930000000018000007a446000020007a245594001e9309651e91dd8
noncomputable def c1351tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4b00ed551b3ad48edce6cab0007551b2ad48edce4000523b739012d48edce40eb523b73903ad48edca404b523b729b2ad48edca40005223201b39203b69900000003201000148edc46ceb523b729
noncomputable def c1351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61338475108) c1351tll c1351tlr
noncomputable def c1351trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1c7a453b889c80076d27272001db480e480f4cc67594001e6d804480f4cc6b39203d331aca9800099e00087a45239565000099e54e60000e0aceb00ed55101120000e0aca980003820008000123896500079b6
noncomputable def c1351trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1d6500f4b4f259403d2d3d56500f4b4f03ac03d22ac04b00f48abb2ac03d22aeceb00f48ab559c76d2c9c0071db4b27259c76d2c9c00000f4893559c7a453b9d671e914ee000876d2c9dd671db4b27
noncomputable def c1351tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 646156195054) c1351trl c1351trr
noncomputable def c1351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63083304273) c1351tl c1351tr
noncomputable def c1351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf43d2203b40038000), (unpackWindows 17 3 5 0x59d603ad655804b5953759cab38967000e7594ab2896559c9039202240020000), c1351t⟩
theorem c1351tll_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tll.values = true := by
  decide +kernel
theorem c1351tlr_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tlr.values = true := by
  decide +kernel
theorem c1351tl_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61338475108) c1351tll c1351tlr (by decide +kernel) c1351tll_closed c1351tlr_closed
theorem c1351trl_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351trl.values = true := by
  decide +kernel
theorem c1351trr_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351trr.values = true := by
  decide +kernel
theorem c1351tr_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 646156195054) c1351trl c1351trr (by decide +kernel) c1351trl_closed c1351trr_closed
theorem c1351t_closed : every (GhostNGram.checkLocal c1351M c1351S 2) c1351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63083304273) c1351tl c1351tr (by decide +kernel) c1351tl_closed c1351tr_closed
noncomputable def c1351 : VerifiedNonhalting4 := ⟨c1351M,
  GhostNGram.check_neverHalts c1351M c1351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1351t_closed)⟩
noncomputable def c1352M : Machine 4 := unpackMachine4 8748161397
noncomputable def c1352tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30cccf3303cc3033c0c00c00f000300cc
noncomputable def c1352tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fcc8cf2f3cbc3203043c130c8f32
noncomputable def c1352tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1352tll c1352tlr
noncomputable def c1352trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff80fe33fbcfe0cf8f3e00f8c3ef0fbf3e
noncomputable def c1352trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00ffff80330cccc0f
noncomputable def c1352tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1352trl c1352trr
noncomputable def c1352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1352tl c1352tr
noncomputable def c1352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1352t⟩
theorem c1352tll_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tll.values = true := by
  decide +kernel
theorem c1352tlr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tlr.values = true := by
  decide +kernel
theorem c1352tl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1352tll c1352tlr (by decide +kernel) c1352tll_closed c1352tlr_closed
theorem c1352trl_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352trl.values = true := by
  decide +kernel
theorem c1352trr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352trr.values = true := by
  decide +kernel
theorem c1352tr_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1352trl c1352trr (by decide +kernel) c1352trl_closed c1352trr_closed
theorem c1352t_closed : every (GhostNGram.checkLocal c1352M c1352S 1) c1352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1352tl c1352tr (by decide +kernel) c1352tl_closed c1352tr_closed
noncomputable def c1352 : VerifiedNonhalting4 := ⟨c1352M,
  GhostNGram.check_neverHalts c1352M c1352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1352t_closed)⟩
noncomputable def c1353M : Machine 4 := unpackMachine4 10028161397
noncomputable def c1353tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33203cc830320030403c13c0c833cc0ff3000cc000c00cf00c3300c01
noncomputable def c1353tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c0f0f003f80cfe00ccc303e0ccf8fff23f3c8f3f2000f83f3e
noncomputable def c1353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c1353tl c1353tr
noncomputable def c1353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1353t⟩
theorem c1353tl_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tl.values = true := by
  decide +kernel
theorem c1353tr_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353tr.values = true := by
  decide +kernel
theorem c1353t_closed : every (GhostNGram.checkLocal c1353M c1353S 2) c1353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c1353tl c1353tr (by decide +kernel) c1353tl_closed c1353tr_closed
noncomputable def c1353 : VerifiedNonhalting4 := ⟨c1353M,
  GhostNGram.check_neverHalts c1353M c1353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1353t_closed)⟩
noncomputable def c1354M : Machine 4 := unpackMachine4 11308161397
noncomputable def c1354tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c00f00333ccc
noncomputable def c1354tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbf3233cbc320f0403230c8f32
noncomputable def c1354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1354tll c1354tlr
noncomputable def c1354trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1354trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fffef3f83fe3ff8333
noncomputable def c1354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1354trl c1354trr
noncomputable def c1354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1354tl c1354tr
noncomputable def c1354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1354t⟩
theorem c1354tll_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tll.values = true := by
  decide +kernel
theorem c1354tlr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tlr.values = true := by
  decide +kernel
theorem c1354tl_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1354tll c1354tlr (by decide +kernel) c1354tll_closed c1354tlr_closed
theorem c1354trl_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354trl.values = true := by
  decide +kernel
theorem c1354trr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354trr.values = true := by
  decide +kernel
theorem c1354tr_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1354trl c1354trr (by decide +kernel) c1354trl_closed c1354trr_closed
theorem c1354t_closed : every (GhostNGram.checkLocal c1354M c1354S 1) c1354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1354tl c1354tr (by decide +kernel) c1354tl_closed c1354tr_closed
noncomputable def c1354 : VerifiedNonhalting4 := ⟨c1354M,
  GhostNGram.check_neverHalts c1354M c1354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1354t_closed)⟩
noncomputable def c1355M : Machine 4 := unpackMachine4 12588161397
noncomputable def c1355tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10f30fccff30ccc00c00f00333ccc
noncomputable def c1355tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef3c8ff2ffcbf3230cbc323cc8cf2
noncomputable def c1355tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1355tll c1355tlr
noncomputable def c1355trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe33fbcfe0ffbf3ef0f833e3cf80fe
noncomputable def c1355trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cc0f00cc333003fc0f
noncomputable def c1355tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1355trl c1355trr
noncomputable def c1355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1355tl c1355tr
noncomputable def c1355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1355t⟩
theorem c1355tll_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tll.values = true := by
  decide +kernel
theorem c1355tlr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tlr.values = true := by
  decide +kernel
theorem c1355tl_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1355tll c1355tlr (by decide +kernel) c1355tll_closed c1355tlr_closed
theorem c1355trl_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355trl.values = true := by
  decide +kernel
theorem c1355trr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355trr.values = true := by
  decide +kernel
theorem c1355tr_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1355trl c1355trr (by decide +kernel) c1355trl_closed c1355trr_closed
theorem c1355t_closed : every (GhostNGram.checkLocal c1355M c1355S 1) c1355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1355tl c1355tr (by decide +kernel) c1355tl_closed c1355tr_closed
noncomputable def c1355 : VerifiedNonhalting4 := ⟨c1355M,
  GhostNGram.check_neverHalts c1355M c1355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1355t_closed)⟩
noncomputable def c1356M : Machine 4 := unpackMachine4 16428161397
noncomputable def c1356tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfccc0f3333ccc33333f0cc03333cccccc333c0cc0c33000cc000c00cf030330f0cc
noncomputable def c1356tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330c10030430c13ff303fcccff33ffcc33f30f3ccfcf3033cc30f33c3ccccf33cfcc
noncomputable def c1356tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261324) c1356tlll c1356tllr
noncomputable def c1356tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30323ff07ffc10ff04f3c1fcf073fc10cf07fcc100f073cc1fc3043cc13f30733c1
noncomputable def c1356tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3e3ffcbfff2fcfcb33f23cfcb3ff23f3cbf0f2cf3cb30f23c0cbf0323c3cbfcf2
noncomputable def c1356tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c1356tlrl c1356tlrr
noncomputable def c1356tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c1356tll c1356tlr
noncomputable def c1356trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f3ef3cf83f3efccfb333e3ccf8cf3ef0cfbf03e30cfb303ef00f8303e3c0f8333e
noncomputable def c1356trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3feff3f8c3fecf3f8ccfef33f8fcfefc3fb30fe3c3f8c0feffcf800fef03f80cfe
noncomputable def c1356trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65342) c1356trll c1356trlr
noncomputable def c1356trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff330fccf3f333cccc3333ccccff333ffffb3ffe3fff8cffe3cffbf3fef3ff80333
noncomputable def c1356trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcffff3f0fcfccf3ff3cff3f3ffccff333f3ccffc33f00cfcc33f0ccfc0f3f
noncomputable def c1356trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261939) c1356trrl c1356trrr
noncomputable def c1356tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209918) c1356trl c1356trr
noncomputable def c1356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49214) c1356tl c1356tr
noncomputable def c1356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c1356t⟩
theorem c1356tlll_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlll.values = true := by
  decide +kernel
theorem c1356tllr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tllr.values = true := by
  decide +kernel
theorem c1356tll_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261324) c1356tlll c1356tllr (by decide +kernel) c1356tlll_closed c1356tllr_closed
theorem c1356tlrl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlrl.values = true := by
  decide +kernel
theorem c1356tlrr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlrr.values = true := by
  decide +kernel
theorem c1356tlr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c1356tlrl c1356tlrr (by decide +kernel) c1356tlrl_closed c1356tlrr_closed
theorem c1356tl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c1356tll c1356tlr (by decide +kernel) c1356tll_closed c1356tlr_closed
theorem c1356trll_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trll.values = true := by
  decide +kernel
theorem c1356trlr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trlr.values = true := by
  decide +kernel
theorem c1356trl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65342) c1356trll c1356trlr (by decide +kernel) c1356trll_closed c1356trlr_closed
theorem c1356trrl_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trrl.values = true := by
  decide +kernel
theorem c1356trrr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trrr.values = true := by
  decide +kernel
theorem c1356trr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261939) c1356trrl c1356trrr (by decide +kernel) c1356trrl_closed c1356trrr_closed
theorem c1356tr_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209918) c1356trl c1356trr (by decide +kernel) c1356trl_closed c1356trr_closed
theorem c1356t_closed : every (GhostNGram.checkLocal c1356M c1356S 2) c1356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49214) c1356tl c1356tr (by decide +kernel) c1356tl_closed c1356tr_closed
noncomputable def c1356 : VerifiedNonhalting4 := ⟨c1356M,
  GhostNGram.check_neverHalts c1356M c1356S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1356t_closed)⟩
noncomputable def c1357M : Machine 4 := unpackMachine4 17708161397
noncomputable def c1357tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c00f00333ccc
noncomputable def c1357tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf2f3c8f320f04c32f0cbf32
noncomputable def c1357tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1357tll c1357tlr
noncomputable def c1357tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffffe0ff8ffe0ccccfefcf80fe0cf803e30fbc3e3cfbcfe
noncomputable def c1357t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1357tl c1357tr
noncomputable def c1357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1357t⟩
theorem c1357tll_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tll.values = true := by
  decide +kernel
theorem c1357tlr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tlr.values = true := by
  decide +kernel
theorem c1357tl_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1357tll c1357tlr (by decide +kernel) c1357tll_closed c1357tlr_closed
theorem c1357tr_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357tr.values = true := by
  decide +kernel
theorem c1357t_closed : every (GhostNGram.checkLocal c1357M c1357S 1) c1357t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1357tl c1357tr (by decide +kernel) c1357tl_closed c1357tr_closed
noncomputable def c1357 : VerifiedNonhalting4 := ⟨c1357M,
  GhostNGram.check_neverHalts c1357M c1357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1357t_closed)⟩
noncomputable def c1358M : Machine 4 := unpackMachine4 18988161397
noncomputable def c1358tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10f30fccff30ccc00c00f00333ccc
noncomputable def c1358tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef3c8ff2ffcbf3230cbc323cc8cf2
noncomputable def c1358tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1358tll c1358tlr
noncomputable def c1358trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffe33fbcfe0ffbf3ef0f833e3cf80fe
noncomputable def c1358trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcff30ccccf3f3cfff3
noncomputable def c1358tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c1358trl c1358trr
noncomputable def c1358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1358tl c1358tr
noncomputable def c1358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1358t⟩
theorem c1358tll_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tll.values = true := by
  decide +kernel
theorem c1358tlr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tlr.values = true := by
  decide +kernel
theorem c1358tl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1358tll c1358tlr (by decide +kernel) c1358tll_closed c1358tlr_closed
theorem c1358trl_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358trl.values = true := by
  decide +kernel
theorem c1358trr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358trr.values = true := by
  decide +kernel
theorem c1358tr_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c1358trl c1358trr (by decide +kernel) c1358trl_closed c1358trr_closed
theorem c1358t_closed : every (GhostNGram.checkLocal c1358M c1358S 1) c1358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1358tl c1358tr (by decide +kernel) c1358tl_closed c1358tr_closed
noncomputable def c1358 : VerifiedNonhalting4 := ⟨c1358M,
  GhostNGram.check_neverHalts c1358M c1358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1358t_closed)⟩
noncomputable def c1359M : Machine 4 := unpackMachine4 21548161397
noncomputable def c1359tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c00f00333ccc
noncomputable def c1359tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc8cf2f3c8f320f04c32f0cbf32
noncomputable def c1359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1359tll c1359tlr
noncomputable def c1359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cffffe0ff8ffe0ccccfefcf80fe0cf803e30fbc3e3cfbcfe
noncomputable def c1359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1359tl c1359tr
noncomputable def c1359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1359t⟩
theorem c1359tll_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tll.values = true := by
  decide +kernel
theorem c1359tlr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tlr.values = true := by
  decide +kernel
theorem c1359tl_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1359tll c1359tlr (by decide +kernel) c1359tll_closed c1359tlr_closed
theorem c1359tr_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359tr.values = true := by
  decide +kernel
theorem c1359t_closed : every (GhostNGram.checkLocal c1359M c1359S 1) c1359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1359tl c1359tr (by decide +kernel) c1359tl_closed c1359tr_closed
noncomputable def c1359 : VerifiedNonhalting4 := ⟨c1359M,
  GhostNGram.check_neverHalts c1359M c1359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1359t_closed)⟩
noncomputable def c1360M : Machine 4 := unpackMachine4 22828161397
noncomputable def c1360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c830f23c3c830320330403c13c0c83fcc0cf300fcc0c3300030033c000cc00f3000c1
noncomputable def c1360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc0f3300cfc0cfe0fcf800fe00ccc333e0c0f8033e3ffc833f23cfc83ff2000f80f3e
noncomputable def c1360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c1360tl c1360tr
noncomputable def c1360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c1360t⟩
theorem c1360tl_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tl.values = true := by
  decide +kernel
theorem c1360tr_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360tr.values = true := by
  decide +kernel
theorem c1360t_closed : every (GhostNGram.checkLocal c1360M c1360S 2) c1360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c1360tl c1360tr (by decide +kernel) c1360tl_closed c1360tr_closed
noncomputable def c1360 : VerifiedNonhalting4 := ⟨c1360M,
  GhostNGram.check_neverHalts c1360M c1360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1360t_closed)⟩
noncomputable def c1361M : Machine 4 := unpackMachine4 24108161397
noncomputable def c1361tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00c00f00fc0ccc
noncomputable def c1361tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c80f233c8f320f04c32f0cbf32
noncomputable def c1361tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1361tll c1361tlr
noncomputable def c1361trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1361trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffffef3f83fe3ff8333
noncomputable def c1361tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1361trl c1361trr
noncomputable def c1361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1361tl c1361tr
noncomputable def c1361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1361t⟩
theorem c1361tll_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tll.values = true := by
  decide +kernel
theorem c1361tlr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tlr.values = true := by
  decide +kernel
theorem c1361tl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1361tll c1361tlr (by decide +kernel) c1361tll_closed c1361tlr_closed
theorem c1361trl_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361trl.values = true := by
  decide +kernel
theorem c1361trr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361trr.values = true := by
  decide +kernel
theorem c1361tr_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1361trl c1361trr (by decide +kernel) c1361trl_closed c1361trr_closed
theorem c1361t_closed : every (GhostNGram.checkLocal c1361M c1361S 1) c1361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1361tl c1361tr (by decide +kernel) c1361tl_closed c1361tr_closed
noncomputable def c1361 : VerifiedNonhalting4 := ⟨c1361M,
  GhostNGram.check_neverHalts c1361M c1361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1361t_closed)⟩
noncomputable def c1362M : Machine 4 := unpackMachine4 25388161397
noncomputable def c1362tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3043cc3f33fcc0330ccc00c00f00fc3ccc
noncomputable def c1362tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ff2ffc803efcc8cf230cbc323ccbcf2
noncomputable def c1362tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1362tll c1362tlr
noncomputable def c1362trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c1362trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0fcc33f3cfccff
noncomputable def c1362tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1362trl c1362trr
noncomputable def c1362t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1362tl c1362tr
noncomputable def c1362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1362t⟩
theorem c1362tll_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tll.values = true := by
  decide +kernel
theorem c1362tlr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tlr.values = true := by
  decide +kernel
theorem c1362tl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1362tll c1362tlr (by decide +kernel) c1362tll_closed c1362tlr_closed
theorem c1362trl_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362trl.values = true := by
  decide +kernel
theorem c1362trr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362trr.values = true := by
  decide +kernel
theorem c1362tr_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1362trl c1362trr (by decide +kernel) c1362trl_closed c1362trr_closed
theorem c1362t_closed : every (GhostNGram.checkLocal c1362M c1362S 1) c1362t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1362tl c1362tr (by decide +kernel) c1362tl_closed c1362tr_closed
noncomputable def c1362 : VerifiedNonhalting4 := ⟨c1362M,
  GhostNGram.check_neverHalts c1362M c1362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1362t_closed)⟩
noncomputable def c1363M : Machine 4 := unpackMachine4 1132161397
noncomputable def c1363t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33e0ccccf23fc803e0304c3200c00cc0f30f32
noncomputable def c1363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1363t⟩
theorem c1363t_closed : every (GhostNGram.checkLocal c1363M c1363S 1) c1363t.values = true := by
  decide +kernel
noncomputable def c1363 : VerifiedNonhalting4 := ⟨c1363M,
  GhostNGram.check_neverHalts c1363M c1363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1363t_closed)⟩
noncomputable def c1364M : Machine 4 := unpackMachine4 2476161397
noncomputable def c1364tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc26803b572089880ed95cc628001d72309a00075c84e28001d72089a00ed5c8c262001e51318480079442262001e51000200079240000000060000049e71804e12001e51089a00075c8
noncomputable def c1364tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x31849dabc5101120000e080449dabc514e3003af14718c00ebc514e1276af14718480ebc51227003af14404480ebc510000000c8040003ce32014e1203af14709c00ebc51
noncomputable def c1364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3339472263516) c1364tll c1364tlr
noncomputable def c1364trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x227003b52bb09c00ed4ae4e30001d2b889c00074aec270001d2bb18c00074aec2620002279384800089ec6120002278002000048e4c620000e080001e4f3820009279d2380449e4f89e
noncomputable def c1364trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x13849db2a47c61276ca91f18480f2a47011203ca91d38480f2a47011276ca91f09c00f2a274e3003ca89c00000f2793226203caef931b80076ca227003ca89f18c00f2a27
noncomputable def c1364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1341237786806) c1364trl c1364trr
noncomputable def c1364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3339471291266) c1364tl c1364tr
noncomputable def c1364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x791e4f01db279c0038000), (unpackWindows 11 3 5 0x18c6138c6138227184c4898e3094e1202240020000), c1364t⟩
theorem c1364tll_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tll.values = true := by
  decide +kernel
theorem c1364tlr_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tlr.values = true := by
  decide +kernel
theorem c1364tl_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3339472263516) c1364tll c1364tlr (by decide +kernel) c1364tll_closed c1364tlr_closed
theorem c1364trl_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364trl.values = true := by
  decide +kernel
theorem c1364trr_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364trr.values = true := by
  decide +kernel
theorem c1364tr_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1341237786806) c1364trl c1364trr (by decide +kernel) c1364trl_closed c1364trr_closed
theorem c1364t_closed : every (GhostNGram.checkLocal c1364M c1364S 2) c1364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3339471291266) c1364tl c1364tr (by decide +kernel) c1364tl_closed c1364tr_closed
noncomputable def c1364 : VerifiedNonhalting4 := ⟨c1364M,
  GhostNGram.check_neverHalts c1364M c1364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1364t_closed)⟩
noncomputable def c1365M : Machine 4 := unpackMachine4 3756161397
noncomputable def c1365tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x320100000a44e32014d95300007a4c01133000eda644e933000eda64011363d23d7a84e9363d23d7a80000000000180000003d2271800000400007a24b2aca00007a4c
noncomputable def c1365tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0x40000048e5595300000382b2a73000003820000001e9138222749a47afd59d2749a47afd5901136000ed5514e936000ed55100089a47afd590008900000382
noncomputable def c1365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1364863297287505) c1365tll c1365tlr
noncomputable def c1365trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 11 0x22679000076d2d2679000076d24e93a3d23d4be01133000f4cc64e933000f4cc6226ca000079b6d26ca000079b6b2aca0000099e4d9530000099e0008901e9199e0113a3d23d4be
noncomputable def c1365trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 10 0xd274901db4b4fd26ca000f4b4f0008901db4b4f2274901db4b4f00000000f48934d956000f48abd26ca01e91eda2274901e919f6d274901e919f6226ca000f4b4f
noncomputable def c1365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 605599010725594) c1365trl c1365trr
noncomputable def c1365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 18205537422) c1365tl c1365tr
noncomputable def c1365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 5 0x3d23d000f401e91000ed3d2270000700000), (unpackWindows 16 4 5 0x4e93a0113a4d9564e936011364d9534e93301133b2acad26ca226cad274922749000890000400000), c1365t⟩
theorem c1365tll_closed : every (GhostNGram.checkLocal c1365M c1365S 3) c1365tll.values = true := by
  decide +kernel
theorem c1365tlr_closed : every (GhostNGram.checkLocal c1365M c1365S 3) c1365tlr.values = true := by
  decide +kernel
theorem c1365tl_closed : every (GhostNGram.checkLocal c1365M c1365S 3) c1365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1364863297287505) c1365tll c1365tlr (by decide +kernel) c1365tll_closed c1365tlr_closed
theorem c1365trl_closed : every (GhostNGram.checkLocal c1365M c1365S 3) c1365trl.values = true := by
  decide +kernel
theorem c1365trr_closed : every (GhostNGram.checkLocal c1365M c1365S 3) c1365trr.values = true := by
  decide +kernel
theorem c1365tr_closed : every (GhostNGram.checkLocal c1365M c1365S 3) c1365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 605599010725594) c1365trl c1365trr (by decide +kernel) c1365trl_closed c1365trr_closed
theorem c1365t_closed : every (GhostNGram.checkLocal c1365M c1365S 3) c1365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 18205537422) c1365tl c1365tr (by decide +kernel) c1365tl_closed c1365tr_closed
noncomputable def c1365 : VerifiedNonhalting4 := ⟨c1365M,
  GhostNGram.check_neverHalts c1365M c1365S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1365t_closed)⟩
noncomputable def c1366M : Machine 4 := unpackMachine4 6316161397
noncomputable def c1366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04fccff300c13333ccc00c03f003303cc
noncomputable def c1366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f3c83f23fc80f2f0c8f32fcc8cf2
noncomputable def c1366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1366tll c1366tlr
noncomputable def c1366trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe03f8cfef3f8f3e30fbc3e0cfbf3e
noncomputable def c1366trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0fcfcc30f3c3f0f3fff833303cc3f3
noncomputable def c1366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1366trl c1366trr
noncomputable def c1366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1366tl c1366tr
noncomputable def c1366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1366t⟩
theorem c1366tll_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tll.values = true := by
  decide +kernel
theorem c1366tlr_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tlr.values = true := by
  decide +kernel
theorem c1366tl_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1366tll c1366tlr (by decide +kernel) c1366tll_closed c1366tlr_closed
theorem c1366trl_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366trl.values = true := by
  decide +kernel
theorem c1366trr_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366trr.values = true := by
  decide +kernel
theorem c1366tr_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1366trl c1366trr (by decide +kernel) c1366trl_closed c1366trr_closed
theorem c1366t_closed : every (GhostNGram.checkLocal c1366M c1366S 1) c1366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1366tl c1366tr (by decide +kernel) c1366tl_closed c1366tr_closed
noncomputable def c1366 : VerifiedNonhalting4 := ⟨c1366M,
  GhostNGram.check_neverHalts c1366M c1366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1366t_closed)⟩
noncomputable def c1367M : Machine 4 := unpackMachine4 8876161397
noncomputable def c1367tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f30cccf3303cc3033c0c00c03f000300cc
noncomputable def c1367tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc80f233cbcf2f0c8f3203043c130cbf32
noncomputable def c1367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1367tll c1367tlr
noncomputable def c1367trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff80fe33fbcfe0cf8f3e00f8c3ef0fbf3e
noncomputable def c1367trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00ffff80330cccc0f
noncomputable def c1367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1367trl c1367trr
noncomputable def c1367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1367tl c1367tr
noncomputable def c1367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1367t⟩
theorem c1367tll_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tll.values = true := by
  decide +kernel
theorem c1367tlr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tlr.values = true := by
  decide +kernel
theorem c1367tl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1367tll c1367tlr (by decide +kernel) c1367tll_closed c1367tlr_closed
theorem c1367trl_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367trl.values = true := by
  decide +kernel
theorem c1367trr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367trr.values = true := by
  decide +kernel
theorem c1367tr_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1367trl c1367trr (by decide +kernel) c1367trl_closed c1367trr_closed
theorem c1367t_closed : every (GhostNGram.checkLocal c1367M c1367S 1) c1367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1367tl c1367tr (by decide +kernel) c1367tl_closed c1367tr_closed
noncomputable def c1367 : VerifiedNonhalting4 := ⟨c1367M,
  GhostNGram.check_neverHalts c1367M c1367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1367t_closed)⟩
noncomputable def c1368M : Machine 4 := unpackMachine4 11436161397
noncomputable def c1368tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00c00f00fc0ccc
noncomputable def c1368tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cbf3203cbc320f0403230c8f32
noncomputable def c1368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1368tll c1368tlr
noncomputable def c1368trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0cf8f3efcf8c3e3fcbff200fbc3e
noncomputable def c1368trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fffef3f83fe3ff8333
noncomputable def c1368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1368trl c1368trr
noncomputable def c1368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1368tl c1368tr
noncomputable def c1368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1368t⟩
theorem c1368tll_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tll.values = true := by
  decide +kernel
theorem c1368tlr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tlr.values = true := by
  decide +kernel
theorem c1368tl_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1368tll c1368tlr (by decide +kernel) c1368tll_closed c1368tlr_closed
theorem c1368trl_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368trl.values = true := by
  decide +kernel
theorem c1368trr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368trr.values = true := by
  decide +kernel
theorem c1368tr_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1368trl c1368trr (by decide +kernel) c1368trl_closed c1368trr_closed
theorem c1368t_closed : every (GhostNGram.checkLocal c1368M c1368S 1) c1368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1368tl c1368tr (by decide +kernel) c1368tl_closed c1368tr_closed
noncomputable def c1368 : VerifiedNonhalting4 := ⟨c1368M,
  GhostNGram.check_neverHalts c1368M c1368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1368t_closed)⟩
noncomputable def c1369M : Machine 4 := unpackMachine4 12716161397
noncomputable def c1369tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10f30fccff30ccc00c03f00333ccc
noncomputable def c1369tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fcbf3230cbc323cc80f2
noncomputable def c1369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1369tll c1369tlr
noncomputable def c1369trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe03f8cfef3f8f3e30fbc3e0cfbf3e
noncomputable def c1369trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00ffff80330cccc0f
noncomputable def c1369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1369trl c1369trr
noncomputable def c1369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1369tl c1369tr
noncomputable def c1369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1369t⟩
theorem c1369tll_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tll.values = true := by
  decide +kernel
theorem c1369tlr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tlr.values = true := by
  decide +kernel
theorem c1369tl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1369tll c1369tlr (by decide +kernel) c1369tll_closed c1369tlr_closed
theorem c1369trl_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369trl.values = true := by
  decide +kernel
theorem c1369trr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369trr.values = true := by
  decide +kernel
theorem c1369tr_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1369trl c1369trr (by decide +kernel) c1369trl_closed c1369trr_closed
theorem c1369t_closed : every (GhostNGram.checkLocal c1369M c1369S 1) c1369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1369tl c1369tr (by decide +kernel) c1369tl_closed c1369tr_closed
noncomputable def c1369 : VerifiedNonhalting4 := ⟨c1369M,
  GhostNGram.check_neverHalts c1369M c1369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1369t_closed)⟩
noncomputable def c1370M : Machine 4 := unpackMachine4 16556161397
noncomputable def c1370tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3ccccf30f3ccf0f33f0cc30f3033cccc333c0cc0c33000cc000c003f030330f0cc
noncomputable def c1370tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c13f307fcc10f304f0c1fc3073cc10c307ffcc003073fccf3f303fcc3ff3330c1
noncomputable def c1370tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53196) c1370tlll c1370tllr
noncomputable def c1370tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf23c3cbf0f2fc0cb30323c0cb30f2fff073fc13ff040fc13cf07f3c10ff043032
noncomputable def c1370tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fbf03ef00f8003e300fb303e3ffcbf3f2cffcb33f23f3cbfcf23cfcbfff2
noncomputable def c1370tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c1370tlrl c1370tlrr
noncomputable def c1370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209857) c1370tll c1370tlr
noncomputable def c1370trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330fef03f830feffcfb3f3e3fcf8c0fef3cfbf33e33cfb333ef0cf8333e3ccf83f3e
noncomputable def c1370trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccff8f3fef0ff803fe30ff833fe3f3f83cfecf3f8ccfefc3f80cfef33fbfcfe
noncomputable def c1370trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c1370trll c1370trlr
noncomputable def c1370trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff330fccf3f333cccc3333ccccff333ffffb3ffe3fffbcffe03ff8cffe0fff80333
noncomputable def c1370trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcffff3f0fcfccf3ff3cff3f3ffccff333f3ccffc33f00cfcc33f0ccfc0f3f
noncomputable def c1370trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261939) c1370trrl c1370trrr
noncomputable def c1370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259070) c1370trl c1370trr
noncomputable def c1370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c1370tl c1370tr
noncomputable def c1370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c1370t⟩
theorem c1370tlll_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tlll.values = true := by
  decide +kernel
theorem c1370tllr_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tllr.values = true := by
  decide +kernel
theorem c1370tll_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53196) c1370tlll c1370tllr (by decide +kernel) c1370tlll_closed c1370tllr_closed
theorem c1370tlrl_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tlrl.values = true := by
  decide +kernel
theorem c1370tlrr_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tlrr.values = true := by
  decide +kernel
theorem c1370tlr_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c1370tlrl c1370tlrr (by decide +kernel) c1370tlrl_closed c1370tlrr_closed
theorem c1370tl_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209857) c1370tll c1370tlr (by decide +kernel) c1370tll_closed c1370tlr_closed
theorem c1370trll_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370trll.values = true := by
  decide +kernel
theorem c1370trlr_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370trlr.values = true := by
  decide +kernel
theorem c1370trl_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c1370trll c1370trlr (by decide +kernel) c1370trll_closed c1370trlr_closed
theorem c1370trrl_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370trrl.values = true := by
  decide +kernel
theorem c1370trrr_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370trrr.values = true := by
  decide +kernel
theorem c1370trr_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261939) c1370trrl c1370trrr (by decide +kernel) c1370trrl_closed c1370trrr_closed
theorem c1370tr_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259070) c1370trl c1370trr (by decide +kernel) c1370trl_closed c1370trr_closed
theorem c1370t_closed : every (GhostNGram.checkLocal c1370M c1370S 2) c1370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c1370tl c1370tr (by decide +kernel) c1370tl_closed c1370tr_closed
noncomputable def c1370 : VerifiedNonhalting4 := ⟨c1370M,
  GhostNGram.check_neverHalts c1370M c1370S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1370t_closed)⟩
noncomputable def c1371M : Machine 4 := unpackMachine4 17836161397
noncomputable def c1371tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c03f00333ccc
noncomputable def c1371tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c80f233c8f320f04c32f0cbf32
noncomputable def c1371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1371tll c1371tlr
noncomputable def c1371trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1371trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffffef3f83fe3ff8333
noncomputable def c1371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1371trl c1371trr
noncomputable def c1371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1371tl c1371tr
noncomputable def c1371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1371t⟩
theorem c1371tll_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tll.values = true := by
  decide +kernel
theorem c1371tlr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tlr.values = true := by
  decide +kernel
theorem c1371tl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1371tll c1371tlr (by decide +kernel) c1371tll_closed c1371tlr_closed
theorem c1371trl_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371trl.values = true := by
  decide +kernel
theorem c1371trr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371trr.values = true := by
  decide +kernel
theorem c1371tr_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1371trl c1371trr (by decide +kernel) c1371trl_closed c1371trr_closed
theorem c1371t_closed : every (GhostNGram.checkLocal c1371M c1371S 1) c1371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1371tl c1371tr (by decide +kernel) c1371tl_closed c1371tr_closed
noncomputable def c1371 : VerifiedNonhalting4 := ⟨c1371M,
  GhostNGram.check_neverHalts c1371M c1371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1371t_closed)⟩
noncomputable def c1372M : Machine 4 := unpackMachine4 19116161397
noncomputable def c1372tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc10f30fccff30ccc00c03f00333ccc
noncomputable def c1372tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff233cbcf23fcbf3230cbc323cc80f2
noncomputable def c1372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1372tll c1372tlr
noncomputable def c1372trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe03f8cfef3f8f3e30fbc3e0cfbf3e
noncomputable def c1372trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fffcc33f3cffcf3fff833333ccff3
noncomputable def c1372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1372trl c1372trr
noncomputable def c1372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1372tl c1372tr
noncomputable def c1372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1372t⟩
theorem c1372tll_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tll.values = true := by
  decide +kernel
theorem c1372tlr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tlr.values = true := by
  decide +kernel
theorem c1372tl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1372tll c1372tlr (by decide +kernel) c1372tll_closed c1372tlr_closed
theorem c1372trl_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372trl.values = true := by
  decide +kernel
theorem c1372trr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372trr.values = true := by
  decide +kernel
theorem c1372tr_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1372trl c1372trr (by decide +kernel) c1372trl_closed c1372trr_closed
theorem c1372t_closed : every (GhostNGram.checkLocal c1372M c1372S 1) c1372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1372tl c1372tr (by decide +kernel) c1372tl_closed c1372tr_closed
noncomputable def c1372 : VerifiedNonhalting4 := ⟨c1372M,
  GhostNGram.check_neverHalts c1372M c1372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1372t_closed)⟩
noncomputable def c1373M : Machine 4 := unpackMachine4 21676161397
noncomputable def c1373tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf3303cc3f300cc00c00f00fc0ccc
noncomputable def c1373tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c80f233c8f320f04c32f0cbf32
noncomputable def c1373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1373tll c1373tlr
noncomputable def c1373trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1373trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffffef3f83fe3ff8333
noncomputable def c1373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1373trl c1373trr
noncomputable def c1373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1373tl c1373tr
noncomputable def c1373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1373t⟩
theorem c1373tll_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tll.values = true := by
  decide +kernel
theorem c1373tlr_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tlr.values = true := by
  decide +kernel
theorem c1373tl_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1373tll c1373tlr (by decide +kernel) c1373tll_closed c1373tlr_closed
theorem c1373trl_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373trl.values = true := by
  decide +kernel
theorem c1373trr_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373trr.values = true := by
  decide +kernel
theorem c1373tr_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1373trl c1373trr (by decide +kernel) c1373trl_closed c1373trr_closed
theorem c1373t_closed : every (GhostNGram.checkLocal c1373M c1373S 1) c1373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1373tl c1373tr (by decide +kernel) c1373tl_closed c1373tr_closed
noncomputable def c1373 : VerifiedNonhalting4 := ⟨c1373M,
  GhostNGram.check_neverHalts c1373M c1373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1373t_closed)⟩
noncomputable def c1374M : Machine 4 := unpackMachine4 24236161397
noncomputable def c1374tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00c03f00333ccc
noncomputable def c1374tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c80f233c8f320f04c32f0cbf32
noncomputable def c1374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1374tll c1374tlr
noncomputable def c1374trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8f3efcfbc3effc803e30f833e
noncomputable def c1374trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cffffef3f83fe3ff8333
noncomputable def c1374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1374trl c1374trr
noncomputable def c1374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1374tl c1374tr
noncomputable def c1374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1374t⟩
theorem c1374tll_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tll.values = true := by
  decide +kernel
theorem c1374tlr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tlr.values = true := by
  decide +kernel
theorem c1374tl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1374tll c1374tlr (by decide +kernel) c1374tll_closed c1374tlr_closed
theorem c1374trl_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374trl.values = true := by
  decide +kernel
theorem c1374trr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374trr.values = true := by
  decide +kernel
theorem c1374tr_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1374trl c1374trr (by decide +kernel) c1374trl_closed c1374trr_closed
theorem c1374t_closed : every (GhostNGram.checkLocal c1374M c1374S 1) c1374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1374tl c1374tr (by decide +kernel) c1374tl_closed c1374tr_closed
noncomputable def c1374 : VerifiedNonhalting4 := ⟨c1374M,
  GhostNGram.check_neverHalts c1374M c1374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1374t_closed)⟩
noncomputable def c1375M : Machine 4 := unpackMachine4 25516161397
noncomputable def c1375tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c130c8fccff300c13333ccc00c03f003303cc
noncomputable def c1375tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8ff2ffc803e33cbcf23ccbf3203c83f2
noncomputable def c1375tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1375tll c1375tlr
noncomputable def c1375trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3fe3ffbffe03f8cfe0cf8f3efcfbcfe
noncomputable def c1375trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0fcc33f3cfccff
noncomputable def c1375tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c1375trl c1375trr
noncomputable def c1375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1375tl c1375tr
noncomputable def c1375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1375t⟩
theorem c1375tll_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tll.values = true := by
  decide +kernel
theorem c1375tlr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tlr.values = true := by
  decide +kernel
theorem c1375tl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1375tll c1375tlr (by decide +kernel) c1375tll_closed c1375tlr_closed
theorem c1375trl_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375trl.values = true := by
  decide +kernel
theorem c1375trr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375trr.values = true := by
  decide +kernel
theorem c1375tr_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c1375trl c1375trr (by decide +kernel) c1375trl_closed c1375trr_closed
theorem c1375t_closed : every (GhostNGram.checkLocal c1375M c1375S 1) c1375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1375tl c1375tr (by decide +kernel) c1375tl_closed c1375tr_closed
noncomputable def c1375 : VerifiedNonhalting4 := ⟨c1375M,
  GhostNGram.check_neverHalts c1375M c1375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1375t_closed)⟩
noncomputable def c1376M : Machine 4 := unpackMachine4 2604193437
noncomputable def c1376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c307cfcc3f0cfc0004c3cf0f00f000c3c30c3c00fc
noncomputable def c1376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fec03cc3ef0c803e03fbccd00cbfc1cf04fc13334c32
noncomputable def c1376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1376tl c1376tr
noncomputable def c1376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1376t⟩
theorem c1376tl_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tl.values = true := by
  decide +kernel
theorem c1376tr_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376tr.values = true := by
  decide +kernel
theorem c1376t_closed : every (GhostNGram.checkLocal c1376M c1376S 1) c1376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1376tl c1376tr (by decide +kernel) c1376tl_closed c1376tr_closed
noncomputable def c1376 : VerifiedNonhalting4 := ⟨c1376M,
  GhostNGram.check_neverHalts c1376M c1376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1376t_closed)⟩
noncomputable def c1377M : Machine 4 := unpackMachine4 1324233437
noncomputable def c1377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf073c10304cfcf3f30c103f0c3cf0f00f000c3c30c3c30fc
noncomputable def c1377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f03fb0fecc3fc3200fbccdff04ccd30c8c3e
noncomputable def c1377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1377tl c1377tr
noncomputable def c1377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1377t⟩
theorem c1377tl_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tl.values = true := by
  decide +kernel
theorem c1377tr_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377tr.values = true := by
  decide +kernel
theorem c1377t_closed : every (GhostNGram.checkLocal c1377M c1377S 1) c1377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1377tl c1377tr (by decide +kernel) c1377tl_closed c1377tr_closed
noncomputable def c1377 : VerifiedNonhalting4 := ⟨c1377M,
  GhostNGram.check_neverHalts c1377M c1377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1377t_closed)⟩
noncomputable def c1378M : Machine 4 := unpackMachine4 2604233437
noncomputable def c1378t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3334c3200f80fc00c3c3030f00c1
noncomputable def c1378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1378t⟩
theorem c1378t_closed : every (GhostNGram.checkLocal c1378M c1378S 1) c1378t.values = true := by
  decide +kernel
noncomputable def c1378 : VerifiedNonhalting4 := ⟨c1378M,
  GhostNGram.check_neverHalts c1378M c1378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1378t_closed)⟩
noncomputable def c1379M : Machine 4 := unpackMachine4 3884233437
noncomputable def c1379tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x747b1ee8726b1ec7ba1c9a8071eb0aa6a001ee900020071eb0aa6a01c7ac135b800099c0008001ee92b798000180000000006009798000180012e0002671c9a8007ba4
noncomputable def c1379tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d520000e08002000048e0393d8f7155354f63dc5501120000e0935b800354d039238f7154000763d7390000000c8040000e3d711012e000d5353548e3dc55
noncomputable def c1379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2927766478568) c1379tll c1379tlr
noncomputable def c1379trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4d7438f63880ed763d8e20393d8f6b19354f63dac603b438f63893548003ac6039238f6b1935600038aaaa6a000123804600038aa0392000eb193548e3dac6
noncomputable def c1379trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x726a01a997ea9a806a65f726b1ee349ea9ac7b8d27000801a997dc9ac7b14f6aa6b1ec53daa9a80714f6001c01c53d9c9a80714f6001d1ec53d800747b8d27
noncomputable def c1379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1330758539490) c1379trl c1379trr
noncomputable def c1379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1965618627726) c1379tl c1379tr
noncomputable def c1379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x3b1e8e3d8f6201c40018000), (unpackWindows 9 3 5 0x26b7012f54d5c9a800e4d5207240020000), c1379t⟩
theorem c1379tll_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379tll.values = true := by
  decide +kernel
theorem c1379tlr_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379tlr.values = true := by
  decide +kernel
theorem c1379tl_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2927766478568) c1379tll c1379tlr (by decide +kernel) c1379tll_closed c1379tlr_closed
theorem c1379trl_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379trl.values = true := by
  decide +kernel
theorem c1379trr_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379trr.values = true := by
  decide +kernel
theorem c1379tr_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1330758539490) c1379trl c1379trr (by decide +kernel) c1379trl_closed c1379trr_closed
theorem c1379t_closed : every (GhostNGram.checkLocal c1379M c1379S 2) c1379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1965618627726) c1379tl c1379tr (by decide +kernel) c1379tl_closed c1379tr_closed
noncomputable def c1379 : VerifiedNonhalting4 := ⟨c1379M,
  GhostNGram.check_neverHalts c1379M c1379S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1379t_closed)⟩
noncomputable def c1380M : Machine 4 := unpackMachine4 7724233437
noncomputable def c1380tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf03f3c0c0f0f3f03ffc03c3c3c3c0f3303fcc00c30000c0f0303f0c0fcf0
noncomputable def c1380tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3c0f0f000f833320fcc80c3e0c0c833cd0ff3430cd033f000c10f3343c32
noncomputable def c1380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c1380tl c1380tr
noncomputable def c1380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1380t⟩
theorem c1380tl_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tl.values = true := by
  decide +kernel
theorem c1380tr_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380tr.values = true := by
  decide +kernel
theorem c1380t_closed : every (GhostNGram.checkLocal c1380M c1380S 2) c1380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c1380tl c1380tr (by decide +kernel) c1380tl_closed c1380tr_closed
noncomputable def c1380 : VerifiedNonhalting4 := ⟨c1380M,
  GhostNGram.check_neverHalts c1380M c1380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1380t_closed)⟩
noncomputable def c1381M : Machine 4 := unpackMachine4 10284233437
noncomputable def c1381tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c1381tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd00c8ccdf334fcdfff00c1f3f03fc3ff03c1
noncomputable def c1381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1381tll c1381tlr
noncomputable def c1381trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cfbff200f8c3e33cbcf2f0c8f32fcc8ff2
noncomputable def c1381trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fffe0c3cf0ff3f83fefcf80fe33f8ffe
noncomputable def c1381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1381trl c1381trr
noncomputable def c1381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1381tl c1381tr
noncomputable def c1381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1381t⟩
theorem c1381tll_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tll.values = true := by
  decide +kernel
theorem c1381tlr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tlr.values = true := by
  decide +kernel
theorem c1381tl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1381tll c1381tlr (by decide +kernel) c1381tll_closed c1381tlr_closed
theorem c1381trl_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381trl.values = true := by
  decide +kernel
theorem c1381trr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381trr.values = true := by
  decide +kernel
theorem c1381tr_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1381trl c1381trr (by decide +kernel) c1381trl_closed c1381trr_closed
theorem c1381t_closed : every (GhostNGram.checkLocal c1381M c1381S 1) c1381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1381tl c1381tr (by decide +kernel) c1381tl_closed c1381tr_closed
noncomputable def c1381 : VerifiedNonhalting4 := ⟨c1381M,
  GhostNGram.check_neverHalts c1381M c1381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1381t_closed)⟩
noncomputable def c1382M : Machine 4 := unpackMachine4 15404233437
noncomputable def c1382t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff33f00f8ccd30cb03ec3070fc0304c3c00c3c3003f0cc1
noncomputable def c1382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1382t⟩
theorem c1382t_closed : every (GhostNGram.checkLocal c1382M c1382S 1) c1382t.values = true := by
  decide +kernel
noncomputable def c1382 : VerifiedNonhalting4 := ⟨c1382M,
  GhostNGram.check_neverHalts c1382M c1382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1382t_closed)⟩
noncomputable def c1383M : Machine 4 := unpackMachine4 16684233437
noncomputable def c1383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c1383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f00f833f3cfccf23337ccd30cbcf2
noncomputable def c1383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1383tl c1383tr
noncomputable def c1383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1383t⟩
theorem c1383tl_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tl.values = true := by
  decide +kernel
theorem c1383tr_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383tr.values = true := by
  decide +kernel
theorem c1383t_closed : every (GhostNGram.checkLocal c1383M c1383S 1) c1383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1383tl c1383tr (by decide +kernel) c1383tl_closed c1383tr_closed
noncomputable def c1383 : VerifiedNonhalting4 := ⟨c1383M,
  GhostNGram.check_neverHalts c1383M c1383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1383t_closed)⟩
noncomputable def c1384M : Machine 4 := unpackMachine4 20524233437
noncomputable def c1384tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c1384tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff34ccdf334fcdfff00c1f3f03fc3ff03c1
noncomputable def c1384tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1384tll c1384tlr
noncomputable def c1384trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cfbff200f8c3e33cbcf2f0c8f32fcc8ff2
noncomputable def c1384trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffffe0cfcf3ff3f83fefcf80fe33f8ffe
noncomputable def c1384tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1384trl c1384trr
noncomputable def c1384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1384tl c1384tr
noncomputable def c1384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1384t⟩
theorem c1384tll_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tll.values = true := by
  decide +kernel
theorem c1384tlr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tlr.values = true := by
  decide +kernel
theorem c1384tl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1384tll c1384tlr (by decide +kernel) c1384tll_closed c1384tlr_closed
theorem c1384trl_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384trl.values = true := by
  decide +kernel
theorem c1384trr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384trr.values = true := by
  decide +kernel
theorem c1384tr_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1384trl c1384trr (by decide +kernel) c1384trl_closed c1384trr_closed
theorem c1384t_closed : every (GhostNGram.checkLocal c1384M c1384S 1) c1384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1384tl c1384tr (by decide +kernel) c1384tl_closed c1384tr_closed
noncomputable def c1384 : VerifiedNonhalting4 := ⟨c1384M,
  GhostNGram.check_neverHalts c1384M c1384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1384t_closed)⟩
noncomputable def c1385M : Machine 4 := unpackMachine4 23084233437
noncomputable def c1385tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3cf3c03f000c3c30fcc3ff0
noncomputable def c1385tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fcd30c8ccdf334fcdfff00c1f3f03fc3ff03c1
noncomputable def c1385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1385tll c1385tlr
noncomputable def c1385trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cfbff200f8c3e33cbcf23ccbf3203c8ff2
noncomputable def c1385trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffffe0cfcf3ff3f83fefcf80fe33f8ffe
noncomputable def c1385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1385trl c1385trr
noncomputable def c1385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1385tl c1385tr
noncomputable def c1385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1385t⟩
theorem c1385tll_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tll.values = true := by
  decide +kernel
theorem c1385tlr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tlr.values = true := by
  decide +kernel
theorem c1385tl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1385tll c1385tlr (by decide +kernel) c1385tll_closed c1385tlr_closed
theorem c1385trl_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385trl.values = true := by
  decide +kernel
theorem c1385trr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385trr.values = true := by
  decide +kernel
theorem c1385tr_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1385trl c1385trr (by decide +kernel) c1385trl_closed c1385trr_closed
theorem c1385t_closed : every (GhostNGram.checkLocal c1385M c1385S 1) c1385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1385tl c1385tr (by decide +kernel) c1385tl_closed c1385tr_closed
noncomputable def c1385 : VerifiedNonhalting4 := ⟨c1385M,
  GhostNGram.check_neverHalts c1385M c1385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1385t_closed)⟩
noncomputable def c1386M : Machine 4 := unpackMachine4 2604273437
noncomputable def c1386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc1c307cfcc3f0cfcc004c3cf0f00f000c3c30c3c00fc
noncomputable def c1386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fef03cc3ef0c803e03fbcfd00cbfc1cf04fc133f4c32
noncomputable def c1386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1386tl c1386tr
noncomputable def c1386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1386t⟩
theorem c1386tl_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tl.values = true := by
  decide +kernel
theorem c1386tr_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386tr.values = true := by
  decide +kernel
theorem c1386t_closed : every (GhostNGram.checkLocal c1386M c1386S 1) c1386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1386tl c1386tr (by decide +kernel) c1386tl_closed c1386tr_closed
noncomputable def c1386 : VerifiedNonhalting4 := ⟨c1386M,
  GhostNGram.check_neverHalts c1386M c1386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1386t_closed)⟩
noncomputable def c1387M : Machine 4 := unpackMachine4 1324313437
noncomputable def c1387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33f4c3200f80fc00c3c3030f00c1
noncomputable def c1387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1387t⟩
theorem c1387t_closed : every (GhostNGram.checkLocal c1387M c1387S 1) c1387t.values = true := by
  decide +kernel
noncomputable def c1387 : VerifiedNonhalting4 := ⟨c1387M,
  GhostNGram.check_neverHalts c1387M c1387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1387t_closed)⟩
noncomputable def c1388M : Machine 4 := unpackMachine4 3884313437
noncomputable def c1388tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c133f4cfcf3f00c1f0f00fc00c3c3030f30fc
noncomputable def c1388tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf30f80fe30cbc3200fb0fe
noncomputable def c1388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1388tl c1388tr
noncomputable def c1388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1388t⟩
theorem c1388tl_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tl.values = true := by
  decide +kernel
theorem c1388tr_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388tr.values = true := by
  decide +kernel
theorem c1388t_closed : every (GhostNGram.checkLocal c1388M c1388S 1) c1388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1388tl c1388tr (by decide +kernel) c1388tl_closed c1388tr_closed
noncomputable def c1388 : VerifiedNonhalting4 := ⟨c1388M,
  GhostNGram.check_neverHalts c1388M c1388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1388t_closed)⟩
noncomputable def c1389M : Machine 4 := unpackMachine4 7724313437
noncomputable def c1389tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9b7f72b00020007cac000837f72b2a9aedf06a4aa6a37c1a9337a8df06a4cdebb7c1a900006df0990cdea00012300000df0990266e000060000000001804d520000602f548000180aa6a000123004c8000b9c
noncomputable def c1389tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x4c8df06dcbd5afdbf700996bf6fdc0265a01bf701356806fdc0bd5a01bf701356bf6fdc0bd53b7eeaf099b8dfbabc4d53b7eeaf13548dfbabcbd52000eaf099b8003abcbd5237eeaf099bedfbabc
noncomputable def c1389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1328352869052) c1389tll c1389tlr
noncomputable def c1389trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x337aedfb7b5013237eded6a9aedfb7b5aa6a37eded6a9a80037a5cdea000de9737a8dfb7b50000000c80404c806fbf40132fdbefd2a9abf6f4ecaa6a01bd3b337a806f4eccdeafdbd3b00003e13201
noncomputable def c1389trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x23f6f867266efdbe15c002006f8674d52fdbe15ef54806f857266e01be15ef54bf6f8570009b7c1738045bf6fec2000837c1738002000058e0132000df740458000382011601bfb09354806f857
noncomputable def c1389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20650637237) c1389trl c1389trr
noncomputable def c1389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20650591964) c1389tl c1389tr
noncomputable def c1389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdbf637ef6f80df07ede01bc0018000), (unpackWindows 8 3 5 0x1324cdf37ad535bd529aa40020000), c1389t⟩
theorem c1389tll_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tll.values = true := by
  decide +kernel
theorem c1389tlr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tlr.values = true := by
  decide +kernel
theorem c1389tl_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1328352869052) c1389tll c1389tlr (by decide +kernel) c1389tll_closed c1389tlr_closed
theorem c1389trl_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389trl.values = true := by
  decide +kernel
theorem c1389trr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389trr.values = true := by
  decide +kernel
theorem c1389tr_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20650637237) c1389trl c1389trr (by decide +kernel) c1389trl_closed c1389trr_closed
theorem c1389t_closed : every (GhostNGram.checkLocal c1389M c1389S 2) c1389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20650591964) c1389tl c1389tr (by decide +kernel) c1389tl_closed c1389tr_closed
noncomputable def c1389 : VerifiedNonhalting4 := ⟨c1389M,
  GhostNGram.check_neverHalts c1389M c1389S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1389t_closed)⟩
noncomputable def c1390M : Machine 4 := unpackMachine4 10284313437
noncomputable def c1390tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c1390tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd30c8cfdf3f4ffdfff00c1f3f03fc3ff03c1
noncomputable def c1390tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c1390tll c1390tlr
noncomputable def c1390trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0cfbff200f8c3e33cbcf20cc8f32fcc8ff2
noncomputable def c1390trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fffe0f3cfcff3f83fefcf80fe33f8ffe
noncomputable def c1390tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c1390trl c1390trr
noncomputable def c1390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1390tl c1390tr
noncomputable def c1390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1390t⟩
theorem c1390tll_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tll.values = true := by
  decide +kernel
theorem c1390tlr_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tlr.values = true := by
  decide +kernel
theorem c1390tl_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c1390tll c1390tlr (by decide +kernel) c1390tll_closed c1390tlr_closed
theorem c1390trl_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390trl.values = true := by
  decide +kernel
theorem c1390trr_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390trr.values = true := by
  decide +kernel
theorem c1390tr_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c1390trl c1390trr (by decide +kernel) c1390trl_closed c1390trr_closed
theorem c1390t_closed : every (GhostNGram.checkLocal c1390M c1390S 1) c1390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1390tl c1390tr (by decide +kernel) c1390tl_closed c1390tr_closed
noncomputable def c1390 : VerifiedNonhalting4 := ⟨c1390M,
  GhostNGram.check_neverHalts c1390M c1390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1390t_closed)⟩
noncomputable def c1391M : Machine 4 := unpackMachine4 14124313437
noncomputable def c1391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30c8cfdf3f403ef3f00fc33f0c3c00c3c30f0f00c1
noncomputable def c1391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1391t⟩
theorem c1391t_closed : every (GhostNGram.checkLocal c1391M c1391S 1) c1391t.values = true := by
  decide +kernel
noncomputable def c1391 : VerifiedNonhalting4 := ⟨c1391M,
  GhostNGram.check_neverHalts c1391M c1391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1391t_closed)⟩
noncomputable def c1392M : Machine 4 := unpackMachine4 15404313437
noncomputable def c1392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f4c3200f80fc00c3c3030f00c1
noncomputable def c1392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1392t⟩
theorem c1392t_closed : every (GhostNGram.checkLocal c1392M c1392S 1) c1392t.values = true := by
  decide +kernel
noncomputable def c1392 : VerifiedNonhalting4 := ⟨c1392M,
  GhostNGram.check_neverHalts c1392M c1392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1392t_closed)⟩
noncomputable def c1393M : Machine 4 := unpackMachine4 16684313437
noncomputable def c1393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33f3cfc0307c3c00c3c3030f00fc
noncomputable def c1393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3f83ff3fffc3e30cbc3200f8cfe
noncomputable def c1393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1393tl c1393tr
noncomputable def c1393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1393t⟩
theorem c1393tl_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tl.values = true := by
  decide +kernel
theorem c1393tr_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393tr.values = true := by
  decide +kernel
theorem c1393t_closed : every (GhostNGram.checkLocal c1393M c1393S 1) c1393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1393tl c1393tr (by decide +kernel) c1393tl_closed c1393tr_closed
noncomputable def c1393 : VerifiedNonhalting4 := ⟨c1393M,
  GhostNGram.check_neverHalts c1393M c1393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1393t_closed)⟩
noncomputable def c1394M : Machine 4 := unpackMachine4 20524313437
noncomputable def c1394tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf04cfdfff03fc3ff00c133f3c3c03f03f000c3c3030f3cfc
noncomputable def c1394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffffff83fe3ff83ff33fbc3e03f803e30cbc3230fbcfe
noncomputable def c1394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1394tl c1394tr
noncomputable def c1394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1394t⟩
theorem c1394tl_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tl.values = true := by
  decide +kernel
theorem c1394tr_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394tr.values = true := by
  decide +kernel
theorem c1394t_closed : every (GhostNGram.checkLocal c1394M c1394S 1) c1394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1394tl c1394tr (by decide +kernel) c1394tl_closed c1394tr_closed
noncomputable def c1394 : VerifiedNonhalting4 := ⟨c1394M,
  GhostNGram.check_neverHalts c1394M c1394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1394t_closed)⟩
noncomputable def c1395M : Machine 4 := unpackMachine4 21804313437
noncomputable def c1395tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xdbe5ce400066f97398ee2001ea900000003201000035b5c4771a800099c0008001ea923598000180000000006009598000180012a0002671db88007aa4
noncomputable def c1395tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x76e2000123a3b8800048e01120000e0b71480003820008000123b71de6f9bc5012a000d73771db6f9bc5dc7635b6f140edb6f9bc503b79be6f1771a80035cd
noncomputable def c1395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63767501765) c1395tll c1395tlr
noncomputable def c1395trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1cb6df799db8adb7de6dc76dbe63780ede6f98dedc779be63780ed8d6d8dedc7635b6379db8806bdb6dc76000e2b8007006bdb68ee201af6d80edb6f98de
noncomputable def c1395trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x76e37cdf3be3b8df37cef76e2b6df3be3b8adb7cef001d7cdf3bddb8806b6d78ee201adb5e3b8df37de6001d7cdf799db8df37de6000801adb5c0072db7cef
noncomputable def c1395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2454755966438) c1395trl c1395trr
noncomputable def c1395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 63753435310) c1395tl c1395tr
noncomputable def c1395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xcdf2dbe6f9badb71ada01ac0018000), (unpackWindows 9 3 5 0x6e3b03b7b8d404ac77176e200380020000), c1395t⟩
theorem c1395tll_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395tll.values = true := by
  decide +kernel
theorem c1395tlr_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395tlr.values = true := by
  decide +kernel
theorem c1395tl_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63767501765) c1395tll c1395tlr (by decide +kernel) c1395tll_closed c1395tlr_closed
theorem c1395trl_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395trl.values = true := by
  decide +kernel
theorem c1395trr_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395trr.values = true := by
  decide +kernel
theorem c1395tr_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2454755966438) c1395trl c1395trr (by decide +kernel) c1395trl_closed c1395trr_closed
theorem c1395t_closed : every (GhostNGram.checkLocal c1395M c1395S 2) c1395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 63753435310) c1395tl c1395tr (by decide +kernel) c1395tl_closed c1395tr_closed
noncomputable def c1395 : VerifiedNonhalting4 := ⟨c1395M,
  GhostNGram.check_neverHalts c1395M c1395S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1395t_closed)⟩
noncomputable def c1396M : Machine 4 := unpackMachine4 23084313437
noncomputable def c1396tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd30c83c1f3f00c133f7c3c03f03f000c3c3030f0cfc
noncomputable def c1396tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffffe0ff8ffe0ffc0fe33f8c3e0fc803ef0fbcfe
noncomputable def c1396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1396tl c1396tr
noncomputable def c1396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1396t⟩
theorem c1396tl_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tl.values = true := by
  decide +kernel
theorem c1396tr_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396tr.values = true := by
  decide +kernel
theorem c1396t_closed : every (GhostNGram.checkLocal c1396M c1396S 1) c1396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1396tl c1396tr (by decide +kernel) c1396tl_closed c1396tr_closed
noncomputable def c1396 : VerifiedNonhalting4 := ⟨c1396M,
  GhostNGram.check_neverHalts c1396M c1396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1396t_closed)⟩
noncomputable def c1397M : Machine 4 := unpackMachine4 172193457
noncomputable def c1397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c100040c1c3070fc33f30f000c00f003f3cfc
noncomputable def c1397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fec00c03e30f80fe00c8c32ff04c0df037c32
noncomputable def c1397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1397tl c1397tr
noncomputable def c1397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1397t⟩
theorem c1397tl_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tl.values = true := by
  decide +kernel
theorem c1397tr_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397tr.values = true := by
  decide +kernel
theorem c1397t_closed : every (GhostNGram.checkLocal c1397M c1397S 1) c1397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1397tl c1397tr (by decide +kernel) c1397tl_closed c1397tr_closed
noncomputable def c1397 : VerifiedNonhalting4 := ⟨c1397M,
  GhostNGram.check_neverHalts c1397M c1397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1397t_closed)⟩
noncomputable def c1398M : Machine 4 := unpackMachine4 236193457
noncomputable def c1398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf07cfc03070c103f30fc00c00f0c3c0cfc
noncomputable def c1398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fec00c03e30f80fe00c8c32ff04c0df037c32
noncomputable def c1398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1398tl c1398tr
noncomputable def c1398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1398t⟩
theorem c1398tl_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tl.values = true := by
  decide +kernel
theorem c1398tr_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398tr.values = true := by
  decide +kernel
theorem c1398t_closed : every (GhostNGram.checkLocal c1398M c1398S 1) c1398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1398tl c1398tr (by decide +kernel) c1398tl_closed c1398tr_closed
noncomputable def c1398 : VerifiedNonhalting4 := ⟨c1398M,
  GhostNGram.check_neverHalts c1398M c1398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1398t_closed)⟩
noncomputable def c1399M : Machine 4 := unpackMachine4 556193457
noncomputable def c1399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x300330c803e030403003f0c0d
noncomputable def c1399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1399t⟩
theorem c1399t_closed : every (GhostNGram.checkLocal c1399M c1399S 1) c1399t.values = true := by
  decide +kernel
noncomputable def c1399 : VerifiedNonhalting4 := ⟨c1399M,
  GhostNGram.check_neverHalts c1399M c1399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1399t_closed)⟩
noncomputable def c1400M : Machine 4 := unpackMachine4 2604233457
noncomputable def c1400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf073c1c0040c1c3070fc33f30f000c00f003f0001
noncomputable def c1400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03cc0f03fb0fe003fc3200f80323037c0d30c8c3e
noncomputable def c1400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1400tl c1400tr
noncomputable def c1400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1400t⟩
theorem c1400tl_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tl.values = true := by
  decide +kernel
theorem c1400tr_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400tr.values = true := by
  decide +kernel
theorem c1400t_closed : every (GhostNGram.checkLocal c1400M c1400S 1) c1400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1400tl c1400tr (by decide +kernel) c1400tl_closed c1400tr_closed
noncomputable def c1400 : VerifiedNonhalting4 := ⟨c1400M,
  GhostNGram.check_neverHalts c1400M c1400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1400t_closed)⟩
noncomputable def c1401M : Machine 4 := unpackMachine4 10284233457
noncomputable def c1401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0fe003c03e30cbc3230fbc0d0f04c0d33f003003c00fc0304032
noncomputable def c1401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1401t⟩
theorem c1401t_closed : every (GhostNGram.checkLocal c1401M c1401S 1) c1401t.values = true := by
  decide +kernel
noncomputable def c1401 : VerifiedNonhalting4 := ⟨c1401M,
  GhostNGram.check_neverHalts c1401M c1401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1401t_closed)⟩
noncomputable def c1402M : Machine 4 := unpackMachine4 20524233457
noncomputable def c1402t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3f03f803f00f8c32f0c8c3e30340c10f040fc00c00f033f3c0d
noncomputable def c1402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1402t⟩
theorem c1402t_closed : every (GhostNGram.checkLocal c1402M c1402S 1) c1402t.values = true := by
  decide +kernel
noncomputable def c1402 : VerifiedNonhalting4 := ⟨c1402M,
  GhostNGram.check_neverHalts c1402M c1402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1402t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part119
