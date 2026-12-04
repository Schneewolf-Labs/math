import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part175
noncomputable def c799M : Machine 4 := unpackMachine4 3171901217
noncomputable def c799tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc4cc310f0c73c31c00c40c31000c0f030000c70c31
noncomputable def c799tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0830cdcc334300200c37030d30cc400f1c03c4c30d
noncomputable def c799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197425) c799tll c799tlr
noncomputable def c799trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc0f30030cc0f33030c0f8c0033cc0830c2cc3083003
noncomputable def c799trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c0fc303ccc0f0f03cc00ff030c000fc003c0c0f
noncomputable def c799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49347) c799trl c799trr
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30ccc00), c799t⟩
theorem c799tll_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tll.values = true := by
  decide +kernel
theorem c799tlr_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tlr.values = true := by
  decide +kernel
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197425) c799tll c799tlr (by decide +kernel) c799tll_closed c799tlr_closed
theorem c799trl_closed : every (GhostNGram.checkLocal c799M c799S 2) c799trl.values = true := by
  decide +kernel
theorem c799trr_closed : every (GhostNGram.checkLocal c799M c799S 2) c799trr.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 2) c799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49347) c799trl c799trr (by decide +kernel) c799trl_closed c799trr_closed
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 2) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 4451901217
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc020c08fcd0c34ccd000bff000c7f3000c3c30f3c00f1
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c3003f0c33c0c0c30f0cc030c0c00330f8f3ec00f303
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 8291901217
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf03c30f3c3c00cc033c08c3e3cfb303
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 15971901217
noncomputable def c802tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333313ccc4fc31ff0c433313c0c7f031000c0f030cc0c40c31
noncomputable def c802tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c30bf0020cc0bf3020c33730cd003c4030df0c34f002
noncomputable def c802tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258865) c802tll c802tlr
noncomputable def c802trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf030cf303fcc0cc0c3fc00c33030c0fbc0033c00f3303
noncomputable def c802trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0fc3c3fcf0fcfc3ffc0fc0c3f0c0ff303f3c0ffcc3f
noncomputable def c802tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245823) c802trl c802trr
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258242) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c802t⟩
theorem c802tll_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tll.values = true := by
  decide +kernel
theorem c802tlr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tlr.values = true := by
  decide +kernel
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258865) c802tll c802tlr (by decide +kernel) c802tll_closed c802tlr_closed
theorem c802trl_closed : every (GhostNGram.checkLocal c802M c802S 2) c802trl.values = true := by
  decide +kernel
theorem c802trr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802trr.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 2) c802tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245823) c802trl c802trr (by decide +kernel) c802trl_closed c802trr_closed
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 2) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258242) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 17251901217
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf03c30f3c3c00cc033c08c3e3cfb303
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 22371901217
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf03c30f3c3c00cc033c08c3e3cfb303
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 23651901217
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcd30080f10c34ccdf3c3ff000c3c30fcc0031
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcf03c30f3c3c00cc030308c3e3cfb303
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 739901437
noncomputable def c806tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc34fc31ff0c400f1030c43c31000c0f030cc0f33c31
noncomputable def c806tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f3fcc08303e303cc3302f0c3430cdcc334f302
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c806t⟩
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tl.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 2) c806tr.values = true := by
  decide +kernel
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 2) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 739901577
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fe303cc30cd0cc08303e030c400f1000c0f030cc0f0030d
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 2) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 803901217
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30037c00dff0c73c313f0c400f1030c4f031fc0c43031000c0f030cc0c43c31
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cfc0f30c0f8f302fcc0bc033fc00b30cd3c00bc30d00c34c30d0c3343302
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208909) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 2) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208909) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 867901217
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c37fc31003c4030d0f0c73c31000c0f030030c4fc31
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f30c0fb303e303ccf3020c33730cd0cc0bf302
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 2) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 2) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 2211901217
noncomputable def c810tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xac78003ba18b1e000ee858fb800391d000001c9454002800391d7bee000e475ef400001800000000ca05f73800018000000000600053800018063d000006000000e4a281
noncomputable def c810tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1634a522c4b18d2948b12c62aa522c6318aa948b1000b4a522c6318c9548b1000aaa522c4058c9548b17bde000ee84002c9548b12c6325522c4058aa948b1
noncomputable def c810tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1715705232289) c810tlll c810tllr
noncomputable def c810tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22c7c954a3d63df25528f63164954a3d015925528f4b164954a3d2b1f25528f62c78e4aa3d63de392a8f63160e4aa3d0158392a8f4b160e4aa3d2b1e392a8f5ef78e4aa3d
noncomputable def c810tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2b1f4a528f62c7d294a3d01594a528f4b165294a3d8c594a528f62c7aa94a3d63deaa528f63162a94a3d0158aa528f4b162a94a3d2b1eaa528f5ef7aa94a3d
noncomputable def c810tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128098970173) c810tlrl c810tlrr
noncomputable def c810tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411844946097) c810tll c810tlr
noncomputable def c810trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23188e4a652016325519480588e4a6527bee0000e38002807262a2c623929949ef7807255d000a0000e3a2c7807255d7bdf4a528f4ac7807255d63de01c95758fb800038e
noncomputable def c810trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2c5801c9eae31600727ab2b1e000103d8f7800040f7bde000103c058d2946522c634a51948b18aa946528c632551948058aa946528c62aa5194a318d294652
noncomputable def c810trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762567804498) c810trll c810trlr
noncomputable def c810trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb1649547d38c592551f4d8f78e4a7d38c583929f4e2c78e4a7d37bde3929f4d8f780037cb7bde000df2c05600037cb63de01c9eadef780727ab8b1e000df2cb160e4a7d3
noncomputable def c810trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x63df4a51f4def7d2947d32c594a51f4e31652947d38b1f4a51f4e2c7aa947d363deaa51f4cb162a947d363df2551f4def7c9547d38c58aa51f4def7aa947d3
noncomputable def c810trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2390091974611) c810trrl c810trrr
noncomputable def c810tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2390015551403) c810trl c810trr
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1715791809085) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x14a5154a495400e439280018000), (unpackWindows 14 3 5 0x1efbb1f78c6258c4058bdef63df163cac7c62c2c5802b00028000), c810t⟩
theorem c810tlll_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tlll.values = true := by
  decide +kernel
theorem c810tllr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tllr.values = true := by
  decide +kernel
theorem c810tll_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1715705232289) c810tlll c810tllr (by decide +kernel) c810tlll_closed c810tllr_closed
theorem c810tlrl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tlrl.values = true := by
  decide +kernel
theorem c810tlrr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tlrr.values = true := by
  decide +kernel
theorem c810tlr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128098970173) c810tlrl c810tlrr (by decide +kernel) c810tlrl_closed c810tlrr_closed
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411844946097) c810tll c810tlr (by decide +kernel) c810tll_closed c810tlr_closed
theorem c810trll_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trll.values = true := by
  decide +kernel
theorem c810trlr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trlr.values = true := by
  decide +kernel
theorem c810trl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762567804498) c810trll c810trlr (by decide +kernel) c810trll_closed c810trlr_closed
theorem c810trrl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trrl.values = true := by
  decide +kernel
theorem c810trrr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trrr.values = true := by
  decide +kernel
theorem c810trr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2390091974611) c810trrl c810trrr (by decide +kernel) c810trrl_closed c810trrr_closed
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2390015551403) c810trl c810trr (by decide +kernel) c810trl_closed c810trr_closed
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1715791809085) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 3491901217
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c30d0c334030dff0c400f130c343c31cf0c4c031000c0f030030c4fc31
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03cf300f3c0cff033303cc303e300ccf302cc0083302fcc0b3033
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 4771901217
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30d00c37030d003c4fc31ff0c700f10f0c4cc31f30c40c31000c0f030c30c73c31
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3300f303cfc0f33c0cf00330c0cff033fcc0b33023cc08c0020c33730cd0cc08303e
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 2) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 15011901217
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c37fc31003c4030d0f0c73c31000c0f030030c4fc31
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303f0c0f8c0f3f03ccf3020c33730cd0cc0bf302
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 2) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 16291901217
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c30d0c334030dff0c400f130c343c31cf0c4f031000c0f030030c4fc31
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03cf303f3c0cff033303cc303ef00ccf302fc0083302fcc0b3033
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 2) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 2) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 17571901217
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0c3430cd003c4030d30c373c313f0c40c31000c0f0300f0c7fc31
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03cf303f3c0cff033303cc303ef00ccf3023c0083302fcc0b3033
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 2) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 22691901217
noncomputable def c816tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa000e474000294a5150001252945400000725150000000ca04000294a2810000000060005380001808c6e00006000000e4a281
noncomputable def c816tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5883348b101639a522c4b18e6948b18c639a522c6318d2948b1000b4a522c4058d2948b12c634a522c4002e6948b1
noncomputable def c816tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672352433) c816tllll c816tlllr
noncomputable def c816tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x63de04d28f5ef78009a3d2b1e04d28f62c78134a3d8c6200662c40560009a3d8c620cd22c405880198b12c6200662c58f78009a3d
noncomputable def c816tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb165294a3d63de9a528f5ef7a694a3d01594a528f4ac7a694a3d01589a528f4b162694a3d8c589a528f62c7a694a3d
noncomputable def c816tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128023341629) c816tllrl c816tllrr
noncomputable def c816tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762494273713) c816tlll c816tllr
noncomputable def c816tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x63df9a528f63166694a3d2b1f9a528f62c7e694a3d7bdf4a528f40566694a3d2b1f4a528f62c7d294a3d63df4a528f4b166694a3d
noncomputable def c816tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x23160019a3d63de0cd28f5ef78334a3d2c5800668f4ac78334a3d01580cd28f4b160334a3d8c580cd28f62c78334a3d
noncomputable def c816tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128129641021) c816tlrll c816tlrlr
noncomputable def c816tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x58c94a5452c62a529516318a94a545000b2529514002a94a5458b1e00668f58f78019a3d7bde00668f4058a94a545
noncomputable def c816tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb18800395d016201c9514b1880725458c6201c9514b188e4a5458c6325295140028e4a545016239295163188e4a545
noncomputable def c816tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762567763269) c816tlrrl c816tlrrr
noncomputable def c816tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 740747745853) c816tlrl c816tlrr
noncomputable def c816tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411173857853) c816tll c816tlr
noncomputable def c816trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c634a51948b18a6946528c629a51948058d294652000a01c98a80588009652000a0000e38002a94a62a000b25298a8058a694652
noncomputable def c816trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb188000be68c620cd1948b1880196528c620065948058833465201639a51948b18e6946528c639a51948b188334652
noncomputable def c816trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411844945490) c816trlll c816trllr
noncomputable def c816trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ef7a94a7ab0158a529eacac7a94a7ab63dea529ead8f78000ca72b1e000123def7800048f2c58000329def78000ca7
noncomputable def c816trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18f780727ab63de3929eadef78e4a7ab2b1e01c9eac0560e4a7ab2b1f2529ead8f7c94a7ab7bdf2529eacac78e4a7ab
noncomputable def c816trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23162300331) c816trlrl c816trlrr
noncomputable def c816trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411758357478) c816trll c816trlr
noncomputable def c816trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x63de04d1f4cb1601347d38c5804d1f4e2c781347d38b1e0025f4d8f780097d30158000df2d8f780037cb7bde000df2def780097d3
noncomputable def c816trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18f7d2947d32c594a51f4e31652947d38b1f4a51f4d8f7a6947d32c589a51f4e31626947d38b1e9a51f4def7a6947d3
noncomputable def c816trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128023341011) c816trrll c816trrlr
noncomputable def c816trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18f783347d32c580cd1f4e31603347d38b1e0cd1f4d8f7e6947d32c599a51f4e31666947d38b1f9a51f4def7e6947d3
noncomputable def c816trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1ef78000ce78c58000339e2c78000ce763de000339d8f780197d32c580065f4e31600197d38b1e0065f4def780197d3
noncomputable def c816trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128025438163) c816trrrl c816trrrr
noncomputable def c816trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128108668883) c816trrl c816trrr
noncomputable def c816tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128022546347) c816trl c816trr
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411758369117) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x1906699a5294a2694026801c8725494a529400240018000), (unpackWindows 12 3 5 0x8c6258c4058bdef63df163cac7c62c2c5802b00028000), c816t⟩
theorem c816tllll_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tllll.values = true := by
  decide +kernel
theorem c816tlllr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tlllr.values = true := by
  decide +kernel
theorem c816tlll_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672352433) c816tllll c816tlllr (by decide +kernel) c816tllll_closed c816tlllr_closed
theorem c816tllrl_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tllrl.values = true := by
  decide +kernel
theorem c816tllrr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tllrr.values = true := by
  decide +kernel
theorem c816tllr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128023341629) c816tllrl c816tllrr (by decide +kernel) c816tllrl_closed c816tllrr_closed
theorem c816tll_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762494273713) c816tlll c816tllr (by decide +kernel) c816tlll_closed c816tllr_closed
theorem c816tlrll_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tlrll.values = true := by
  decide +kernel
theorem c816tlrlr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tlrlr.values = true := by
  decide +kernel
theorem c816tlrl_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128129641021) c816tlrll c816tlrlr (by decide +kernel) c816tlrll_closed c816tlrlr_closed
theorem c816tlrrl_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tlrrl.values = true := by
  decide +kernel
theorem c816tlrrr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tlrrr.values = true := by
  decide +kernel
theorem c816tlrr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762567763269) c816tlrrl c816tlrrr (by decide +kernel) c816tlrrl_closed c816tlrrr_closed
theorem c816tlr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 740747745853) c816tlrl c816tlrr (by decide +kernel) c816tlrl_closed c816tlrr_closed
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411173857853) c816tll c816tlr (by decide +kernel) c816tll_closed c816tlr_closed
theorem c816trlll_closed : every (GhostNGram.checkLocal c816M c816S 2) c816trlll.values = true := by
  decide +kernel
theorem c816trllr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816trllr.values = true := by
  decide +kernel
theorem c816trll_closed : every (GhostNGram.checkLocal c816M c816S 2) c816trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411844945490) c816trlll c816trllr (by decide +kernel) c816trlll_closed c816trllr_closed
theorem c816trlrl_closed : every (GhostNGram.checkLocal c816M c816S 2) c816trlrl.values = true := by
  decide +kernel
theorem c816trlrr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816trlrr.values = true := by
  decide +kernel
theorem c816trlr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23162300331) c816trlrl c816trlrr (by decide +kernel) c816trlrl_closed c816trlrr_closed
theorem c816trl_closed : every (GhostNGram.checkLocal c816M c816S 2) c816trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411758357478) c816trll c816trlr (by decide +kernel) c816trll_closed c816trlr_closed
theorem c816trrll_closed : every (GhostNGram.checkLocal c816M c816S 2) c816trrll.values = true := by
  decide +kernel
theorem c816trrlr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816trrlr.values = true := by
  decide +kernel
theorem c816trrl_closed : every (GhostNGram.checkLocal c816M c816S 2) c816trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128023341011) c816trrll c816trrlr (by decide +kernel) c816trrll_closed c816trrlr_closed
theorem c816trrrl_closed : every (GhostNGram.checkLocal c816M c816S 2) c816trrrl.values = true := by
  decide +kernel
theorem c816trrrr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816trrrr.values = true := by
  decide +kernel
theorem c816trrr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128025438163) c816trrrl c816trrrr (by decide +kernel) c816trrrl_closed c816trrrr_closed
theorem c816trr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128108668883) c816trrl c816trrr (by decide +kernel) c816trrl_closed c816trrr_closed
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 2) c816tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128022546347) c816trl c816trr (by decide +kernel) c816trl_closed c816trr_closed
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 2) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411758369117) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 3619901217
noncomputable def c817tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f060000d25000039d5c54000007871500003c38a04000000328100013ab8a07b060135715000a01ceb02f0e8009ac0ec3a0026b020c28009a980000000060005580001802c3a0026b03b060000281
noncomputable def c817tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x876e9abaf04b0ea6aebc1bdee9abaf0405ba6aebc12dee9abaf07b7ba6aebc1016001ebac7b78001aeb18760006bac4b78001aeb1000a000f0b61d826aeeb1bde0006bac4002a6aebc1
noncomputable def c817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4056059743525) c817tll c817tlr
noncomputable def c817trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xedee04d60ea1db813583a2dee04d60e8002800058e016e04d60eaf7b813583a876004d5dd6f780135775ede004d5dd40580135775ec3a9abaf04b060003d4d2de004d5dd60c28000302
noncomputable def c817trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x16001cd95c05800039e3ede0002595cb780009657bde0002595e1d800096578760000120cb0e800386a614c000120ef0e800086a000a39d60e8002807883aec3a00021aa1d8000060f
noncomputable def c817tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4058342709306) c817trl c817trr
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3233748282305) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1e073a813500e600240018000), (unpackWindows 17 3 5 0x761dbc3a58761dbf6f7bdee5bdc05bc3b0ede17bc0b7800b0ec1906140028000), c817t⟩
theorem c817tll_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tll.values = true := by
  decide +kernel
theorem c817tlr_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tlr.values = true := by
  decide +kernel
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4056059743525) c817tll c817tlr (by decide +kernel) c817tll_closed c817tlr_closed
theorem c817trl_closed : every (GhostNGram.checkLocal c817M c817S 2) c817trl.values = true := by
  decide +kernel
theorem c817trr_closed : every (GhostNGram.checkLocal c817M c817S 2) c817trr.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4058342709306) c817trl c817trr (by decide +kernel) c817trl_closed c817trr_closed
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 2) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3233748282305) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 8739901217
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccd0c340cd0cc7ff000c40f1f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfcc3f0cfcfcf333c3cf00f3cf8fc230f8f023f34c02330b033
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 10019901217
noncomputable def c819tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7ff000c4c3133c3cf000c3c30fcc0ff0
noncomputable def c819tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333430d3c37f0d0034c0d3cc7f3103c7c0d
noncomputable def c819tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c819tll c819tlr
noncomputable def c819trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0bf02330bcc2300bc020f34fcdff34f02
noncomputable def c819trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3f00fcc3f0cfcccf0f330f8f3ec0cf3f3
noncomputable def c819tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c819trl c819trr
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c819t⟩
theorem c819tll_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tll.values = true := by
  decide +kernel
theorem c819tlr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tlr.values = true := by
  decide +kernel
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c819tll c819tlr (by decide +kernel) c819tll_closed c819tlr_closed
theorem c819trl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819trl.values = true := by
  decide +kernel
theorem c819trr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819trr.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c819trl c819trr (by decide +kernel) c819trl_closed c819trr_closed
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 11299901217
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd0c3433103c4ccdffc3cf03fc3f3000c3c3033c0031
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30cfcf3f00fc3cf3f3cc3cf3ec0ccfc23c08cc230fb333
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 16419901217
noncomputable def c821tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c4fff00c0c40c310cfc0f3f0000c0f0303c3c03ff0
noncomputable def c821tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf34cf0d0c33730cd00c34c30d003c4c00dcc0340f0d
noncomputable def c821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c821tll c821tlr
noncomputable def c821trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff083f023fc0833c23c008330203f343fcdcff34f302
noncomputable def c821trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33fffcff3303fcc3ff30fcfc3f3f00ccc0f3f03cccff3
noncomputable def c821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c821trl c821trr
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 4 3 2 0x3c3300), c821t⟩
theorem c821tll_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tll.values = true := by
  decide +kernel
theorem c821tlr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tlr.values = true := by
  decide +kernel
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c821tll c821tlr (by decide +kernel) c821tll_closed c821tlr_closed
theorem c821trl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821trl.values = true := by
  decide +kernel
theorem c821trr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821trr.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c821trl c821trr (by decide +kernel) c821trl_closed c821trr_closed
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 2) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 21539901217
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd0c3433103c4ccdffc3cf03fc3f3000c3c3033c0031
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03fc3cf3f3ccfcf3ec0ccfc23c08cc230fb333
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 24099901217
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd0c3433103c4ccdffc3cf03fc3f3000c3c3033c0031
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcfff03fc3cf3f3ccfcf3ec0ccfc23c08cc230fb333
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 1123901237
noncomputable def c824tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3300cf033ff00fc33f000330f0fcc00f00cc0030c0c3c30ccc3cf0
noncomputable def c824tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf1c3c4cf1f0c703130c40f1ff303cccf330ccfc300ccf330031
noncomputable def c824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c824tll c824tlr
noncomputable def c824trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcdf334fcdfc3730d3c34ccdf03700d3037ff1cfc4ff1003430d
noncomputable def c824trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f3cccf0f3fffbcfe3ffb033fcfbc3e3cfbf02f008f0230f8cfe
noncomputable def c824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c824trl c824trr
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c824t⟩
theorem c824tll_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tll.values = true := by
  decide +kernel
theorem c824tlr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tlr.values = true := by
  decide +kernel
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c824tll c824tlr (by decide +kernel) c824tll_closed c824tlr_closed
theorem c824trl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824trl.values = true := by
  decide +kernel
theorem c824trr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824trr.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c824trl c824trr (by decide +kernel) c824trl_closed c824trr_closed
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 1123901257
noncomputable def c825tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1f9ec2139e82e7a39ce7a1f9e80739e87e7ba8427a0b9e80739e82e7b084e7a0b9e80039e87e7a000e7a0b9e80001800000000060005680001802e7a0001430b9eea109e8
noncomputable def c825tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x10d420573d5435081500003d40a040000f50815cf543d420573d500002810000000ca04b9ece739e82e7b09ce7a1f9ec2739e87e7b39ce7a00006a10281
noncomputable def c825tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2172865952232) c825tlll c825tllr
noncomputable def c825tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcf5f0d5f344002cf57cd1000a3d5f3473d78f57cd1000b0d5f3440028003d352e7b3d420f7aa28009c99cf553d42054000007a8152e7ba841ea40028077cd1
noncomputable def c825tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb39ea197aa2ce7a865000b09ea197aa2c27a865cf5f09ea1940028e7a865ea8a39ea194002c21a865000a01ea197aa2807a865ea8b086a1973d78e7a865
noncomputable def c825tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3562624351441) c825tlrl c825tlrr
noncomputable def c825tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 83167253) c825tll c825tlr
noncomputable def c825trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x145c8e73d75ebf239cf5d7afcc213d750173084f5d545cc213d75017239cf5d405c8073d75517201cf5d405cea10d750172000f5d545c8003d755173a8435d7afc8073d75
noncomputable def c825trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb0d4290b3d7c350a4251720003a980028f50a42cf5e3d4290bafcce73d75ea8a0000c0805cce73d75517309cf5d7afcc273d75517339cf5d4002800068e
noncomputable def c825trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24899960181) c825trll c825trlr
noncomputable def c825trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xebf309ebb7805cce7aede017239ebb7bafc8e7aede017309ebb7bafc807aede0173086bb7805c8003edecf5f3d42908002807aa42017201ebb7bafcc21aede
noncomputable def c825trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xebe939eaf0c05a0003beb016909eaf0fafa427abc3016939eaf0fafa421abc3016839eaf0fafa007abc3514c000120c05a007abc30169086af0fafa0e7abc3
noncomputable def c825trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4053591895774) c825trrl c825trrr
noncomputable def c825tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754256450) c825trl c825trr
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3562623445093) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x9cf509e873d421a00f539ce1398e73842601ce7a843501ea1a8400018000), (unpackWindows 9 3 5 0x173debf2a2e405ce7afcf55d5140028000), c825t⟩
theorem c825tlll_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tlll.values = true := by
  decide +kernel
theorem c825tllr_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tllr.values = true := by
  decide +kernel
theorem c825tll_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2172865952232) c825tlll c825tllr (by decide +kernel) c825tlll_closed c825tllr_closed
theorem c825tlrl_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tlrl.values = true := by
  decide +kernel
theorem c825tlrr_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tlrr.values = true := by
  decide +kernel
theorem c825tlr_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3562624351441) c825tlrl c825tlrr (by decide +kernel) c825tlrl_closed c825tlrr_closed
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 83167253) c825tll c825tlr (by decide +kernel) c825tll_closed c825tlr_closed
theorem c825trll_closed : every (GhostNGram.checkLocal c825M c825S 2) c825trll.values = true := by
  decide +kernel
theorem c825trlr_closed : every (GhostNGram.checkLocal c825M c825S 2) c825trlr.values = true := by
  decide +kernel
theorem c825trl_closed : every (GhostNGram.checkLocal c825M c825S 2) c825trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24899960181) c825trll c825trlr (by decide +kernel) c825trll_closed c825trlr_closed
theorem c825trrl_closed : every (GhostNGram.checkLocal c825M c825S 2) c825trrl.values = true := by
  decide +kernel
theorem c825trrr_closed : every (GhostNGram.checkLocal c825M c825S 2) c825trrr.values = true := by
  decide +kernel
theorem c825trr_closed : every (GhostNGram.checkLocal c825M c825S 2) c825trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4053591895774) c825trrl c825trrr (by decide +kernel) c825trrl_closed c825trrr_closed
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754256450) c825trl c825trr (by decide +kernel) c825trl_closed c825trr_closed
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 2) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3562623445093) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 1123901277
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3f100c3733f1f03c433f13cfc4fc31ff0c7f00c000c0f030030c400f1
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303cfc0f33c3fbf0fec00cff3020c0fbc0020c33730cd0cc0b303e
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcfcc3f00), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 2) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 1123901297
noncomputable def c827tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2df718c638000000032812df638c6380b7d80718e02df78746380b7dba318e02df6ec3a380b7d80038e02df63c3a3836dd80001800000000060005580001802df60001030b7dc70e8e0
noncomputable def c827tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2e1d875d000a38e1d74002bb15bc9000a01d6f240028f15bc9000b1c56f24b7d80076a1000a000f0b4000470e71500003c38a040003b0e715000001e1c54b7d8078735
noncomputable def c827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102556289) c827tll c827tlr
noncomputable def c827trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2bb0e93a000b1c3a4eafb68000d9e016f18c71b4002800058e000a3c3a4e805be1d1c6d016e38c71b405b8f0ec6d000b18e1d76fb68003c6d016e01c71b405bba31c6d
noncomputable def c827trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x594638abb0164000eb8c0590e38abb016401e2aec05961d8abb0164e8e2aec05bba38dd6016f18e375805be1d8dd6016e000f75805b8078dd6016e38e375afb40000383
noncomputable def c827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671582522) c827trl c827trr
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732137309) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x118e1d1c0e38c3b001e2318ba311c638744038c70e761c3c380018000), (unpackWindows 5 3 5 0x16fb016f7db40028000), c827t⟩
theorem c827tll_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tll.values = true := by
  decide +kernel
theorem c827tlr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tlr.values = true := by
  decide +kernel
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102556289) c827tll c827tlr (by decide +kernel) c827tll_closed c827tlr_closed
theorem c827trl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827trl.values = true := by
  decide +kernel
theorem c827trr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827trr.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671582522) c827trl c827trr (by decide +kernel) c827trl_closed c827trr_closed
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 2) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732137309) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 1123901337
noncomputable def c828tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0cf3c3ff000c3c30fcc000c
noncomputable def c828tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d3fc7ff10034cf1ff3003103c7cf1
noncomputable def c828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c828tll c828tlr
noncomputable def c828trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf023f37fcd3008ccd0c34f0dfc37ccd
noncomputable def c828trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3c0cf333c3cfcfef0f8f3efcfbffe
noncomputable def c828tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c828trl c828trr
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c828t⟩
theorem c828tll_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tll.values = true := by
  decide +kernel
theorem c828tlr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tlr.values = true := by
  decide +kernel
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c828tll c828tlr (by decide +kernel) c828tll_closed c828tlr_closed
theorem c828trl_closed : every (GhostNGram.checkLocal c828M c828S 1) c828trl.values = true := by
  decide +kernel
theorem c828trr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828trr.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 1) c828tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c828trl c828trr (by decide +kernel) c828trl_closed c828trr_closed
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 1123901357
noncomputable def c829tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf033f0cf333cf000c3c30fcc3ff0
noncomputable def c829tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3034ff103c4cf1f3c7ff1
noncomputable def c829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c829tll c829tlr
noncomputable def c829trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3eff34c023c0bccd3c37f0d3334fcd
noncomputable def c829trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cfffe3cfbf3ef3fb033
noncomputable def c829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c829trl c829trr
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c829t⟩
theorem c829tll_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tll.values = true := by
  decide +kernel
theorem c829tlr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tlr.values = true := by
  decide +kernel
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c829tll c829tlr (by decide +kernel) c829tll_closed c829tlr_closed
theorem c829trl_closed : every (GhostNGram.checkLocal c829M c829S 1) c829trl.values = true := by
  decide +kernel
theorem c829trr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829trr.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 1) c829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c829trl c829trr (by decide +kernel) c829trl_closed c829trr_closed
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 1123901377
noncomputable def c830tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fccf033f0cf333cf000c3c30fcc3ff0
noncomputable def c830tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3034ff103c4cf1f3c7ff1
noncomputable def c830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c830tll c830tlr
noncomputable def c830trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3eff34c023c0bccd3c37f0d3334fcd
noncomputable def c830trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cfffe3cfbf3ef3fb033
noncomputable def c830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c830trl c830trr
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c830t⟩
theorem c830tll_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tll.values = true := by
  decide +kernel
theorem c830tlr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tlr.values = true := by
  decide +kernel
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c830tll c830tlr (by decide +kernel) c830tll_closed c830tlr_closed
theorem c830trl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830trl.values = true := by
  decide +kernel
theorem c830trr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830trr.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c830trl c830trr (by decide +kernel) c830trl_closed c830trr_closed
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 1123901437
noncomputable def c831tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf0f3f3cf3f3cf000c3c30fcc3ff0
noncomputable def c831tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03400d3034ff103c4cf1f3c7ff1
noncomputable def c831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c831tll c831tlr
noncomputable def c831trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3eff34c023c0bccd3c37f0d3334fcd
noncomputable def c831trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcf333c3cfffe3cfbf3ef3fb033
noncomputable def c831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c831trl c831trr
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c831t⟩
theorem c831tll_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tll.values = true := by
  decide +kernel
theorem c831tlr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tlr.values = true := by
  decide +kernel
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c831tll c831tlr (by decide +kernel) c831tll_closed c831tlr_closed
theorem c831trl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831trl.values = true := by
  decide +kernel
theorem c831trr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831trr.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c831trl c831trr (by decide +kernel) c831trl_closed c831trr_closed
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part175
