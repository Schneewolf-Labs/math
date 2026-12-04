import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part166
noncomputable def c895M : Machine 4 := unpackMachine4 20524788957
noncomputable def c895tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca067f9edbba647c6603ee9f27f980fba7c015e03ee910057edbba640000000060000000fba3c0001b6ee8f1f19edbba64
noncomputable def c895tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x233fb774bcd8cfe7dd2f37f3f9f74bcd2be2ddd2f34002b774bbd0000ddd0a04002800048d000a7dd2ef4af89f74bcd
noncomputable def c895tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32981633) c895tlll c895tllr
noncomputable def c895tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x979603e20000e09f1980003829fe60000e080559f6deed000a03ed744002edbb5d10156001fbb4055b76deed
noncomputable def c895tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3f3f80fb9b6000bb6f5eb8af880fb9b68cfe03ee6d800780008a62be2000267a33f800099efcfe000267800280fd7ae
noncomputable def c895tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 115963798) c895tlrl c895tlrr
noncomputable def c895tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4346430835661) c895tll c895tlr
noncomputable def c895trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e7dd23780f8edbb6d27e63b6edb4a798edbb6d203e203edb49f9880fb6d28cffb6ee6dbf3fedbb9b6015fba5f31a79880fb6d2
noncomputable def c895trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f199f6dfeefcf2ddd2379f198007fee9fe6001ffb8afcb7748de8cf27dd237bf3c9f748de001eddd237a33cb7748de
noncomputable def c895trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 755007703262) c895trll c895trlr
noncomputable def c895trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x79f6ddc77c67ba5f3fa7f9ee97cfe001e001f71c0579f6d8f67c66ddb7fba7f9b76dfee015e001e3d8057b76d8f6
noncomputable def c895trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3f3f8007dcffcf2ddb771caf88007dcf8cfe001f73cafcb76ddc78cf27db771ff3c9f6ddc7001eddb771e33cb76ddc7
noncomputable def c895trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 755007675847) c895trrl c895trrr
noncomputable def c895tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2747067195374) c895trl c895trr
noncomputable def c895t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754016041398) c895tl c895tr
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdb7603edbba1f746eda7db40038000), (unpackWindows 12 3 5 0xfcff19fff3cc6792bf33fcdf1995f1015e003c0028000), c895t⟩
theorem c895tlll_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tlll.values = true := by
  decide +kernel
theorem c895tllr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tllr.values = true := by
  decide +kernel
theorem c895tll_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32981633) c895tlll c895tllr (by decide +kernel) c895tlll_closed c895tllr_closed
theorem c895tlrl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tlrl.values = true := by
  decide +kernel
theorem c895tlrr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tlrr.values = true := by
  decide +kernel
theorem c895tlr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 115963798) c895tlrl c895tlrr (by decide +kernel) c895tlrl_closed c895tlrr_closed
theorem c895tl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4346430835661) c895tll c895tlr (by decide +kernel) c895tll_closed c895tlr_closed
theorem c895trll_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trll.values = true := by
  decide +kernel
theorem c895trlr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trlr.values = true := by
  decide +kernel
theorem c895trl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 755007703262) c895trll c895trlr (by decide +kernel) c895trll_closed c895trlr_closed
theorem c895trrl_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trrl.values = true := by
  decide +kernel
theorem c895trrr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trrr.values = true := by
  decide +kernel
theorem c895trr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 755007675847) c895trrl c895trrr (by decide +kernel) c895trrl_closed c895trrr_closed
theorem c895tr_closed : every (GhostNGram.checkLocal c895M c895S 2) c895tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2747067195374) c895trl c895trr (by decide +kernel) c895trl_closed c895trr_closed
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 2) c895t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754016041398) c895tl c895tr (by decide +kernel) c895tl_closed c895tr_closed
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 20524789037
noncomputable def c896tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d33f4ffcfff00f133f3cfc00c3c30f0f03fc
noncomputable def c896tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fc3fe3ffbffe03f8cfef0c8c3ef0fbcfe
noncomputable def c896t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c896tl c896tr
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c896t⟩
theorem c896tl_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tl.values = true := by
  decide +kernel
theorem c896tr_closed : every (GhostNGram.checkLocal c896M c896S 1) c896tr.values = true := by
  decide +kernel
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c896tl c896tr (by decide +kernel) c896tl_closed c896tr_closed
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 20524789057
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3230f4cfdf3f7ffc00c03fc3ff00f1
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3ffbffe33ffcfef0f80fe33f83fe
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 20524789077
noncomputable def c898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff33fbc3e03fbcfef0c80f130f4ffc00c03fcfff0c3e
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c898t⟩
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  decide +kernel
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 20524789097
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fcc3e03f8c3d00c03fc03c7c32
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 20524789137
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff43f130f4cfd3ff3ffc00c03f00ff00f1
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcffefff8cff33fbcfe30fbc3e03f83fe
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 20524789157
noncomputable def c901tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6627dd6ed40001f75281000a00012340f880fbaf40000000060000000fbabccc5a03eebd00000003281
noncomputable def c901tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8b7a0002678000000979600007dade59bd98000382001e7dd6f1400280fb5d503e20000e0a3d98000382
noncomputable def c901tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3545662708661) c901tll c901tlr
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x7c7a001f73c0078007dc78b7a001f73f3168007eee06727dd637b39c9f758de03e2001fbbb39880fb6d6ce73badf31819880fb6d60033badf31800780008a6001e03ee2b80006eb7cbe0673badf31800c9f758de
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2138491062686) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1f67dd40038000), (unpackWindows 11 3 5 0xf8f62dee73906720067398833103e2003f3168000), c901t⟩
theorem c901tll_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tll.values = true := by
  decide +kernel
theorem c901tlr_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tlr.values = true := by
  decide +kernel
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3545662708661) c901tll c901tlr (by decide +kernel) c901tll_closed c901tlr_closed
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 2) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 2) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2138491062686) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 22188788817
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc83fdf0c8c3d00c033003c4f3d
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc3c333fcf3e0fcbff230f80fe
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 22828788817
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fc83fd3ff7ffd0fc4c3d00c03f003c4cfd
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffffe0fcccfff3f83fef0f80fe33f8ffe
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 23084788817
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ffbcfe0ffbffe03f8c3ef0f8c3d00c00f1f0c8cfe
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 24748788817
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccff0ffc0fe30f8f3e0f0fcf2f0cbf3230f40300cc00f13cf7ff2
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 25388788817
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03f8ffdf0c8c3e0fc4c3d00c03f003c4cfd
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffff83f3f3f83fe3ff8cff
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 4269588817
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03c003303ccfe03fb0fef3fbc3df3c4c3dc3c4030c0c00f133c7002
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 4589588817
noncomputable def c908tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0b3c2c3f4cfdc00b0f130f7c3000c0c3003c40fd
noncomputable def c908tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc33cccf30ccc0f033c3fecff80fe00fb03ec3f8033
noncomputable def c908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c908tl c908tr
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c908t⟩
theorem c908tl_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tl.values = true := by
  decide +kernel
theorem c908tr_closed : every (GhostNGram.checkLocal c908M c908S 1) c908tr.values = true := by
  decide +kernel
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c908tl c908tr (by decide +kernel) c908tl_closed c908tr_closed
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 3885908817
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3c0fe303c3c2cc0b0c2cf080fd30f4f3d3cc003030c033003c7002
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 4590228817
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008cfdc00b0f100c3c3003c4c3d
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc33303c3fec0f80fec3fb3fe
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 4590388817
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf30ccc0f0ff80fec3fb3fec008c3d33f40f100c3c30c3c703e
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 3886708837
noncomputable def c912tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f130f4ccc00c0c30c033ccc
noncomputable def c912tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec3f8ff2c0c83f2cfcbff2
noncomputable def c912t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c912tl c912tr
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c912t⟩
theorem c912tl_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tl.values = true := by
  decide +kernel
theorem c912tr_closed : every (GhostNGram.checkLocal c912M c912S 1) c912tr.values = true := by
  decide +kernel
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c912tl c912tr (by decide +kernel) c912tl_closed c912tr_closed
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 3886708857
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c3df0c40f1c3c7cccc0c7c0c00c0c303330c31
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe303cff2ffc80fef3c83f2c3f703233cb3f2
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 1) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 3886708897
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4c3d03f7ccc00c0c3033300f1
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fec03cff2c0c83f2cfcbff2
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 3886708937
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff30fccc3cf303f0c03030330c3c33333f0cc3c33cf0cccc00030cc0c33c30cfcc33ff0
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0f003f8300f0cfc8c33233cc83ff2300c8c3fd33ff4c0fd0c0f43c3d333f4cc32
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 2) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 2) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 3886708957
noncomputable def c916tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0c3033c0c3c30cf000c0c303cc0ff0
noncomputable def c916tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f403dc0f40f1f330fccff330f1
noncomputable def c916tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c916tll c916tlr
noncomputable def c916trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2cff7032cccb0fdccf4f3d03f43fd
noncomputable def c916trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f0fe303cff233c83f2cfc80fe
noncomputable def c916tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c916trl c916trr
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c916t⟩
theorem c916tll_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tll.values = true := by
  decide +kernel
theorem c916tlr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tlr.values = true := by
  decide +kernel
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c916tll c916tlr (by decide +kernel) c916tll_closed c916tlr_closed
theorem c916trl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916trl.values = true := by
  decide +kernel
theorem c916trr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916trr.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c916trl c916trr (by decide +kernel) c916trl_closed c916trr_closed
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 3886708997
noncomputable def c917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb03230f40fdc3f7ccc03c4c0c00c0c3033330f1
noncomputable def c917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc3cf0fc03cc0f0c3c0fec3fb3f2c3c83f23fc800f
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c917t⟩
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  decide +kernel
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 3886709057
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f4c3df0f40fdf3f00f100c0c3033f30f1
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccfef3f8c0fffc80fe0fcb3f23fcb0fe
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 3886709097
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4c3d03f7cfc00c0c3033f00f1
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f0fe303fff20fcb3f23fc80fe
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 3886709137
noncomputable def c920tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x7d35db4438d8400034d91150d4d76df3850d39f4d76cd0d28d4d76df380000034d76d10a34e0d35db3450d3834d76cd11507000003000000000000c00d287000003000000135db0c00a34e7d35db34
noncomputable def c920tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x38d280003647404540000d91d0000176c3140400050000090d0001535db2434d38d6df4d78400045b7d35e10d38d0034d78438d8576df4dd004615db7d3740004400d35e1000000000c501
noncomputable def c920tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4814658392932) c920tll c920tlr
noncomputable def c920trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x50d3976df353800110036615228d3800033539434e0000cd4e28d3976df353800005db2511634e3400d984a80454000007020115176df74d4e34a000007020000000094458d38d6df7612a
noncomputable def c920trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x45435b7d3397cd38d4d76ca7f34a3400d3397d150d0034ce5f34a35b7d3397cd38d00000a0f000440000509ce34a7d35cd6e38d2834d735b804540d35cd6e01151f4d735b800114d76d427
noncomputable def c920tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 74859372882) c920trl c920trr
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 249908539415861) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x5db7d35db7d35c34d76df4c00d30000c0000), (unpackWindows 9 3 6 0x45400045434e28d39150d34e34d28d38d280000), c920t⟩
theorem c920tll_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tll.values = true := by
  decide +kernel
theorem c920tlr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tlr.values = true := by
  decide +kernel
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4814658392932) c920tll c920tlr (by decide +kernel) c920tll_closed c920tlr_closed
theorem c920trl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trl.values = true := by
  decide +kernel
theorem c920trr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trr.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 74859372882) c920trl c920trr (by decide +kernel) c920trl_closed c920trr_closed
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 249908539415861) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 3886709157
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032303f433fdccff400f1000c330303c3f0303d
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333cf0c03f300f0cf3c0ffeccfc800fe303f8cffe
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 2) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 2) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 2) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 3886709197
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c4c3d03f7cfc00c0c3033f00f1
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf303c3cfcf3c0fe0fcb3f23fcb0fe
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 4591188817
noncomputable def c923t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf30ccc0f0ff80fec3fb3fec0c8c3d33f40f100c3c30c3c703e
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c923t⟩
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  decide +kernel
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 3887508837
noncomputable def c924tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x75834000795e162150001e5600156258e781d205589639e0746962000006871881a9634cf580000000000c01621a000003000000258c70c0000150001e560
noncomputable def c924tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1e58d5400059631cb0d61d6001e58cd588119634cb3d0000231c31404000500000b0d81a580007225156201e58da9c0000000031405621100000b0d
noncomputable def c924tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 431120235189900) c924tll c924tlr
noncomputable def c924trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x81a5879634c8800000002d5160000231cb545805581e58dd1e2156000001c09835e0000070269620000345a556208d33d1690156000001c0800001e58c702
noncomputable def c924trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x5587401e5623d62150000182f0005658c760bd88159634d82f61d6000073659d60d00001e1f5588234cb551a05581e58dd4e5587479639d8800150000182f
noncomputable def c924tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 463478511031622) c924trl c924trr
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 463478518801237) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x79479639634e58c70001c0000), (unpackWindows 13 3 6 0x1562055875881a61d62055801562069662055621500055d60d696200000), c924t⟩
theorem c924tll_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tll.values = true := by
  decide +kernel
theorem c924tlr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tlr.values = true := by
  decide +kernel
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 431120235189900) c924tll c924tlr (by decide +kernel) c924tll_closed c924tlr_closed
theorem c924trl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924trl.values = true := by
  decide +kernel
theorem c924trr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924trr.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 463478511031622) c924trl c924trr (by decide +kernel) c924trl_closed c924trr_closed
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 463478518801237) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 3887508857
noncomputable def c925tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x7470c5010001400002435748b75535f605d22c00077d81148b75535f600000000031404000f75535f4800f49f761697122d87dd85a440000000000c0000007dd1c3000003c00077d21148b0001df60
noncomputable def c925tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x122d8000007020000077dd1c08b61a35f755852d86877dd5614f49a35f7558500f4800001c0800000077dd3d00001535f74f5845254d7dd2d6114801df74b525d20077dd2d49749535f74b4f49a1df75585
noncomputable def c925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 23585736973) c925tll c925tlr
noncomputable def c925trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x122d87dd54d6a6114800072df922d835f751563d25cd7dd852922d81df7515600f49f75535a8b6111df7614a3d25c77dd852803d21df7571e0000000093c58000074724f1600f48d7dd5c78b61135f7614a
noncomputable def c925trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x2d845535f49dcf49754d7d2775d22df75560dcb6110077d2773d25c01df49dc000f000012270003df747489d148b0000181f61149d54d2df925d275534b7e5d22c0000607d148b7dd55837
noncomputable def c925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 323058850188158) c925trl c925trr
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 905398018) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x1535f0077cd7dd1df75f75575535f7470001c0000), (unpackWindows 10 3 6 0x48b60f49749749845200f48b6110003d748b4522c0000), c925t⟩
theorem c925tll_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tll.values = true := by
  decide +kernel
theorem c925tlr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tlr.values = true := by
  decide +kernel
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 23585736973) c925tll c925tlr (by decide +kernel) c925tll_closed c925tlr_closed
theorem c925trl_closed : every (GhostNGram.checkLocal c925M c925S 2) c925trl.values = true := by
  decide +kernel
theorem c925trr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925trr.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 2) c925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 323058850188158) c925trl c925trr (by decide +kernel) c925trl_closed c925trr_closed
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 2) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 905398018) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 3887508877
noncomputable def c926tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8b96001f321d4a66fba44a5299bee9100d766fba440000000060000066e7180001a001f2e1aea66fba44
noncomputable def c926tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72e40000e0800000f9bb5035c0000e09d1700f9bad0001738ca04002800048d000b9b9d23691700f9bad
noncomputable def c926tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c926tll c926tlr
noncomputable def c926trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa45c001d79a9489f37dba745c001d799ae89f37dba00000025a580005ce9696035c7cde279d489f37dba
noncomputable def c926trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa52203e5d7dae880f975f752203e5d7c006800072775287cde3ba94a1f378ee8b96000247c006e6e7727
noncomputable def c926tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1849553025262) c926trl c926trr
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32732034) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf93e6f9b9c0038000), (unpackWindows 12 3 5 0xa528ea51aea52917522d7469173a2e035c00362e58000), c926t⟩
theorem c926tll_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tll.values = true := by
  decide +kernel
theorem c926tlr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tlr.values = true := by
  decide +kernel
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c926tll c926tlr (by decide +kernel) c926tll_closed c926tlr_closed
theorem c926trl_closed : every (GhostNGram.checkLocal c926M c926S 2) c926trl.values = true := by
  decide +kernel
theorem c926trr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926trr.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1849553025262) c926trl c926trr (by decide +kernel) c926trl_closed c926trr_closed
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 2) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32732034) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 3887509077
noncomputable def c927tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8b96001f321d5ae6fbac4ad6b9beeb100d766fbac40000000060000066e7180001a001f2e1aeae6fbac4
noncomputable def c927tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72e40000e0800000f9bb5035c0000e09d1700f9bad0001738ca04002800048d000b9b9d236b1700f9bad
noncomputable def c927tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c927tll c927tlr
noncomputable def c927trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xac5c001d79ab589f37dba745c001d799ae89f37dba00000025a580005ce9696035c7cde279d589f37dba
noncomputable def c927trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad6203e5d7dae880f975f756203e5d7c0068000727756a7cde3bab5a9f378ee8b96000247c006e6e7727
noncomputable def c927tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1849687242990) c927trl c927trr
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32732034) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf93e6f9b9c0038000), (unpackWindows 12 3 5 0xad6aead5aead6b17562d746b173a2e035c00362e58000), c927t⟩
theorem c927tll_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tll.values = true := by
  decide +kernel
theorem c927tlr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tlr.values = true := by
  decide +kernel
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c927tll c927tlr (by decide +kernel) c927tll_closed c927tlr_closed
theorem c927trl_closed : every (GhostNGram.checkLocal c927M c927S 2) c927trl.values = true := by
  decide +kernel
theorem c927trr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927trr.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 2) c927tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1849687242990) c927trl c927trr (by decide +kernel) c927trl_closed c927trr_closed
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 2) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32732034) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 3887509137
noncomputable def c928tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x64e3281000a00012340f86f3dbcc9c16001f7400000003281001e001f700007e7b7dc0000000006000006f271809c179edf6c20b66f3dbcc
noncomputable def c928tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x17de4e080f8000038282e80000e080001f7938284e1dbef2b400000fbcbd64e003ef2b613800fbcad64e1dbef2b400076fbcbd
noncomputable def c928tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787641485) c928tll c928tlr
noncomputable def c928trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x64e19edd7b9f09df79ec264e0001d7ba13800075ee5b267de7b09f099f79ec2000193a5e580f81f7999e03e17de66796c9df79ec2
noncomputable def c928trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7c27dbee19d6c980fb8677c2603ee19d6c9f6fb867001e000209c007ef2782782d87de67da0b65f799f69c16000287e705ef3d65f
noncomputable def c928tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2282883872238) c928trl c928trr
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38806) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x6f3dedf603eefbc9f79cf6fbc9c0038000), (unpackWindows 9 3 5 0x3e135b2709c193801f0001f05b27058000), c928t⟩
theorem c928tll_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tll.values = true := by
  decide +kernel
theorem c928tlr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tlr.values = true := by
  decide +kernel
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787641485) c928tll c928tlr (by decide +kernel) c928tll_closed c928tlr_closed
theorem c928trl_closed : every (GhostNGram.checkLocal c928M c928S 2) c928trl.values = true := by
  decide +kernel
theorem c928trr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928trr.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 2) c928tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2282883872238) c928trl c928trr (by decide +kernel) c928trl_closed c928trr_closed
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 2) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38806) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 3887509157
noncomputable def c929tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1938ca067058007dd00000000ca040f86f3fbcc000000006000006f27180001e001f701ef86f3fbcc
noncomputable def c929tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7bfbbcfdb75ef7e7f7ec103fbbcfdb74007e7f7ec1000bbc9d23613800fbcad000003ef2f40f7e7f7ec1
noncomputable def c929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089805) c929tll c929tlr
noncomputable def c929trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1f9fb5fd9f099f79fc284e0001d7b800064e979682e80000e080001f7938200000025e580f81f7999e
noncomputable def c929trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7c2603ee19c0f7ef3f8377bdfbcfe0dc00780008277bdf9fb5fd9ef81f799fe9c16000287c007ef27827
noncomputable def c929tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66546751478) c929trl c929trr
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66571993986) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x379f80fb3ef3bc9c0038000), (unpackWindows 9 3 5 0x3e1384e0f7c00f83def03de003e7058000), c929t⟩
theorem c929tll_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tll.values = true := by
  decide +kernel
theorem c929tlr_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tlr.values = true := by
  decide +kernel
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089805) c929tll c929tlr (by decide +kernel) c929tll_closed c929tlr_closed
theorem c929trl_closed : every (GhostNGram.checkLocal c929M c929S 2) c929trl.values = true := by
  decide +kernel
theorem c929trr_closed : every (GhostNGram.checkLocal c929M c929S 2) c929trr.values = true := by
  decide +kernel
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 2) c929tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66546751478) c929trl c929trr (by decide +kernel) c929trl_closed c929trr_closed
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 2) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66571993986) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 3887509177
noncomputable def c930tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca040005ce328103e1bcf6f319366f3dbcc84d9bcf6f327058007dd084d9dbf6f300078007dc064d9dbf6f300006f271800000000060000076e71800001dbf6ef00f876fdbcc
noncomputable def c930tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5ce9796000193a5e580001f7938282e80000e080005fb738200000025e5a13800fbcad000003ef2f4002ef2748d000a0001234002f6e748d64e003ef2b40f80000382
noncomputable def c930tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 105788033) c930tll c930tlr
noncomputable def c930trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x64d97ede7da1365fb79f664e0001d7ba6c99f79ec27c267de7b0a13800075ee001f7edfb0a6c9e7b7eb27c279edfaca6c9dfb7eb203e19ede6780f81f7999e7c277edfac8007e7b7ec2
noncomputable def c930trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x26c980fb8677c2603ee19e6c9ef3d65f9b27dbf597df09f6fd65f7c27bcf597c0078000827001fdb9e09e1361f799f684d99ede7d99361f799f69c16000287c007ef27827
noncomputable def c930tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1732591188470) c930trl c930trr
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66672359838) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x379ef6fd01f67de73dbdfb7de4fdb9c0038000), (unpackWindows 10 3 5 0x1f09cd9384e0c9c00f8000f84d8c9b27058000), c930t⟩
theorem c930tll_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tll.values = true := by
  decide +kernel
theorem c930tlr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tlr.values = true := by
  decide +kernel
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 105788033) c930tll c930tlr (by decide +kernel) c930tll_closed c930tlr_closed
theorem c930trl_closed : every (GhostNGram.checkLocal c930M c930S 2) c930trl.values = true := by
  decide +kernel
theorem c930trr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930trr.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 2) c930tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1732591188470) c930trl c930trr (by decide +kernel) c930trl_closed c930trr_closed
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 2) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66672359838) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 3951828817
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cb03ef0f703233c8cf1f3c40f100c3030c3c4c3d
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf300cc0ff03f3fe3ffbcfec3f8cfe0ffbffe
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 1) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 4591828817
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333cc33303c3fe03fb0fecff8cf233f7032c3c4030f0c00f130f703e
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 5357908817
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03f003303ccfe03fb0fef3fbc3df3c4c3dc3c4030c0c00f133c4002
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 5359508817
noncomputable def c934tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd3fc7ff130f70f10fc70f000c00f003c73f1
noncomputable def c934tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc00f00f303cffefff83fe03fb0fecff8003
noncomputable def c934t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c934tl c934tr
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c934t⟩
theorem c934tl_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tl.values = true := by
  decide +kernel
theorem c934tr_closed : every (GhostNGram.checkLocal c934M c934S 1) c934tr.values = true := by
  decide +kernel
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c934tl c934tr (by decide +kernel) c934tl_closed c934tr_closed
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 5549428817
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0f080fec00cc3d00c0c3003c40fd
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 5549908817
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3f3c3303f30303fb003c30c0fd30f4f3d3cc003030c033003c43c2
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 5550228817
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x8f3d03f40f100c0c303cc0c3d
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f3c3303f3030f080fec00f0c3
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 5550388817
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3f3c3303f303c00c303c30c3c23cf40fd03c403030c0f3030f40fe
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 5551028817
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcbcfd0fcb0fdf0f40fd33f7cf1c3c4cf1f0c0030c0c0c3003c4c3d
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333f00f000f003303cffe0ffb3fe33fbff203fb0fef3fbffe
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 5551508817
noncomputable def c940tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21278016cc084a19af72c00078008cc0649e005b3021280016cb00000000060000066a718064a0005b2c192866bdcb0
noncomputable def c940tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x83240b66af4002e6a758d00000466af400054e3281649f9af7302127e6bdcc00000000ca04002800058d
noncomputable def c940tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2120998080) c940tlll c940tllr
noncomputable def c940tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x212d80165e583255ee7705f0957b9dc164b600597960c902d9dc100015ee6af60c957b9abd7c255ee6af5f0902d9dc1
noncomputable def c940tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x93e16cd7b2a5065b35eca03e16cd7b28000000b79684b79af579400023353820001dcd4e0800054eb796
noncomputable def c940tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1730308462053) c940tlrl c940tlrr
noncomputable def c940tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2132722686653) c940tll c940tlr
noncomputable def c940trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf85b3591f7c255eadfb80f8000040303e08cd647df0902cb7ee03e1dcd7b2a4f87735eca83240b2dfba0c957ab7ee
noncomputable def c940trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8324046615d927e6bd82f849f9af60bd927801682f94180002c8c007800082f001f9a9e0be127801682f
noncomputable def c940trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66696993055) c940trll c940trlr
noncomputable def c940trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1928001666793e00002d6d928000866784a0002199df0957b985783240b6615df0902d985783255ee615e5060000b5b
noncomputable def c940trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x93e1dcd65de4f85b359779419dcd65de4f8233597764a19af599e12866bd66794188cd65de5065b35977
noncomputable def c940trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2278480242279) c940trrl c940trrr
noncomputable def c940tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2132720851031) c940trl c940trr
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2544356253386) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19af6bdc82d90232005bb9adb35466a00233538000), (unpackWindows 11 3 5 0xf84a0c9425064a127c00f8424f649e003e5060000), c940t⟩
theorem c940tlll_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tlll.values = true := by
  decide +kernel
theorem c940tllr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tllr.values = true := by
  decide +kernel
theorem c940tll_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2120998080) c940tlll c940tllr (by decide +kernel) c940tlll_closed c940tllr_closed
theorem c940tlrl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tlrl.values = true := by
  decide +kernel
theorem c940tlrr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tlrr.values = true := by
  decide +kernel
theorem c940tlr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1730308462053) c940tlrl c940tlrr (by decide +kernel) c940tlrl_closed c940tlrr_closed
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2132722686653) c940tll c940tlr (by decide +kernel) c940tll_closed c940tlr_closed
theorem c940trll_closed : every (GhostNGram.checkLocal c940M c940S 2) c940trll.values = true := by
  decide +kernel
theorem c940trlr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940trlr.values = true := by
  decide +kernel
theorem c940trl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66696993055) c940trll c940trlr (by decide +kernel) c940trll_closed c940trlr_closed
theorem c940trrl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940trrl.values = true := by
  decide +kernel
theorem c940trrr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940trrr.values = true := by
  decide +kernel
theorem c940trr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2278480242279) c940trrl c940trrr (by decide +kernel) c940trrl_closed c940trrr_closed
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2132720851031) c940trl c940trr (by decide +kernel) c940trl_closed c940trr_closed
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 2) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2544356253386) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 5551988817
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4c3d3cf4f3000c0c300cc00f1
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f3c3303f0c303fb003cc0c3c3
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 5869268817
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc0f03fb3c23f0b0fec3f4c3d03f40f100c0c30c3c43c2
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 5869428817
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0ccc0f03fb3c23f0b0fec3f4c3d03f40f100c0c30c3c43c2
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 5869588817
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c203f70fd0f0b0f100c0c3003c4c3d
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc0f033f03303fb0fe00cc00f
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 5870868817
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff233f7cfd0fc8c3d03f40f100c0c30c3c70fd
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc0cf00f303cffefff83fe03fb0fecff8033
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 5871028817
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203f70fd0fcb0f100c0c3003c4c3d
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033303ccfeffc80fec3fbcfe
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 5871188817
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203f70fd0fcb0f100c0c3003c4c3d
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c033ffc80fec3fb033
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 5871668817
noncomputable def c948tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4ff1ffc4c3dc3c43f100c0c3003c73f1
noncomputable def c948tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2fff43f2cfcb3fd33f7cfd0ff4ffd
noncomputable def c948tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c948tll c948tlr
noncomputable def c948trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff8033c0cf3fe03fb0fe0ff8ffe
noncomputable def c948trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccf303c0cfc33fccf
noncomputable def c948tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c948trl c948trr
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c948t⟩
theorem c948tll_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tll.values = true := by
  decide +kernel
theorem c948tlr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tlr.values = true := by
  decide +kernel
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c948tll c948tlr (by decide +kernel) c948tll_closed c948tlr_closed
theorem c948trl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948trl.values = true := by
  decide +kernel
theorem c948trr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948trr.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c948trl c948trr (by decide +kernel) c948trl_closed c948trr_closed
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 5871828817
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fb0fe0fcb3f23fc8c3d03f40f100c0c30c3c70fd
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3f00f303f033cff8033003c0cf
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 5998708817
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333f00f303c0330ffb3fec0cc0fe33f4c32c3c4030f0c00f130f70fe
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 6189428817
noncomputable def c951tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f133c3cf000c00f0c3c00f1
noncomputable def c951tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c23ff7ffd0f083fd30f4cfdf3f73fd
noncomputable def c951tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c951tll c951tlr
noncomputable def c951trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffe00cf0330ffb3feff080fec3f8ffe
noncomputable def c951trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cccf303c0cfc33fccf
noncomputable def c951tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c951trl c951trr
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c951t⟩
theorem c951tll_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tll.values = true := by
  decide +kernel
theorem c951tlr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tlr.values = true := by
  decide +kernel
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c951tll c951tlr (by decide +kernel) c951tll_closed c951tlr_closed
theorem c951trl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951trl.values = true := by
  decide +kernel
theorem c951trr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951trr.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c951trl c951trr (by decide +kernel) c951trl_closed c951trr_closed
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 6189908817
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3f3f3303f33303fb033c3cc3fd30f4f3d3fc00300cc0cf003c43c2
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 6190228817
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x8f3d0ff40f100c0cf03fc0c3d
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f3f3303f3330f080fec0cf0f3
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 6190388817
noncomputable def c954tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3e19acf361ef80009cd883e00027362d060009cd80000000060000054c9180001e00273000f80009cd8
noncomputable def c954tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e04e77061680139db1000004e6af4002800058d83e19acf36000000032810000648ca04002d4c958d
noncomputable def c954tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128263986392) c954tlll c954tllr
noncomputable def c954tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x9cd4c09efde6b35e583f79acd796d0d80095e57bf600257960fd80095e503f79acd796d07d679dc17bdf59e77060f7d679dc1001f59e7705ef78139dc183de04e7706d078139dc103df59e77040fd80095e5
noncomputable def c954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66439060929) c954tll c954tlr
noncomputable def c954trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x19a9920e0cb00004837c2c000120ed07d66b7ee7bdf59adfba0f7d66b7ee03e0000120c007d66b7eeb41e04adfba168012b7ee7bde04adfb8000192b796001e04adfb80f7812b7ee83de04adfb80f7d66b7ee
noncomputable def c954trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x85a0002599def82735b4f7c2c04e615def7e6b382f001f53260bc0f7e6b382f83df9ace0be0f7800982f03de00260bdef7800982f03e19a9ac9ed060000b277be00002c9e0f80000b27001e00020bed07800982f
noncomputable def c954tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2133297682843) c954trl c954trr
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 46998) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4e539ae6b3a99200273530000), (unpackWindows 12 3 5 0x7c2d0b420f83df003e1683e0f7bdef03de003ed060000), c954t⟩
theorem c954tlll_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tlll.values = true := by
  decide +kernel
theorem c954tllr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tllr.values = true := by
  decide +kernel
theorem c954tll_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128263986392) c954tlll c954tllr (by decide +kernel) c954tlll_closed c954tllr_closed
theorem c954tlr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tlr.values = true := by
  decide +kernel
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66439060929) c954tll c954tlr (by decide +kernel) c954tll_closed c954tlr_closed
theorem c954trl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954trl.values = true := by
  decide +kernel
theorem c954trr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954trr.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2133297682843) c954trl c954trr (by decide +kernel) c954trl_closed c954trr_closed
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 2) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 46998) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 6191028817
noncomputable def c955tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f133c3cf000c00f0c3c00f1
noncomputable def c955tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2cff4ffd33f7cfd0ff7ffd
noncomputable def c955tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c955tll c955tlr
noncomputable def c955trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fffe00cf0330ffb3fec3f8cfef3f8ffe
noncomputable def c955trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccf303fc0f033fccf
noncomputable def c955tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12303) c955trl c955trr
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c955t⟩
theorem c955tll_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tll.values = true := by
  decide +kernel
theorem c955tlr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tlr.values = true := by
  decide +kernel
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c955tll c955tlr (by decide +kernel) c955tll_closed c955tlr_closed
theorem c955trl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955trl.values = true := by
  decide +kernel
theorem c955trr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955trr.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12303) c955trl c955trr (by decide +kernel) c955trl_closed c955trr_closed
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 6191508817
noncomputable def c956tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800058d000b9a9d6360f80009cd80000000ca0400054e3281941800273600f80009cd80000000060000066a7180001e0027301ef80009cd8
noncomputable def c956tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x250d80095e500009cd4e080fd80095e57bf600257960fd80095e57bde04e77060f78139dc1000004e6af40078139dc103de04e77065078139dc1
noncomputable def c956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2278481436081) c956tll c956tlr
noncomputable def c956trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f0b000048303e09cd647e128012b7ee03e0000120e0cb00004837bde04adfba0f7812b7ee000153ade58007812b7ee03de04adfba507812b7ee
noncomputable def c956trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x84a0002599e0f7800982f941e00260bdf090139857001f9a9e0bc0f7800982f7be00002c9e0f80000b27001e00020bdef7800982f
noncomputable def c956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2544231254823) c956trl c956trr
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 46998) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1394e6a00273538000), (unpackWindows 12 3 5 0x7c2509420f83df003e1283e0f7bdef03de003e5060000), c956t⟩
theorem c956tll_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tll.values = true := by
  decide +kernel
theorem c956tlr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tlr.values = true := by
  decide +kernel
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2278481436081) c956tll c956tlr (by decide +kernel) c956tll_closed c956tlr_closed
theorem c956trl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956trl.values = true := by
  decide +kernel
theorem c956trr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956trr.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2544231254823) c956trl c956trr (by decide +kernel) c956trl_closed c956trr_closed
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 2) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 46998) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part166
