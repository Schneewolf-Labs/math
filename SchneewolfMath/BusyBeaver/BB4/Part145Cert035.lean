import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2857M : Machine 4 := unpackMachine4 8258396477
noncomputable def c2857tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3330c303000cc033c0c3cc0330ccc0c3000c3030f0c3f30
noncomputable def c2857tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc80f2c0cbcfd00c8332c3f7cf103f70f1fc300f133c4cfd
noncomputable def c2857tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c2857tll c2857tlr
noncomputable def c2857trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3330cf03fc0c3c30c0cc03f00c0030fcb3f2c00f303
noncomputable def c2857trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cffc3cccfcf3c30fcc3cc0f003f00ff03cf0f
noncomputable def c2857tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16323) c2857trl c2857trr
noncomputable def c2857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2857tl c2857tr
noncomputable def c2857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2857t⟩
theorem c2857tll_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tll.values = true := by
  decide +kernel
theorem c2857tlr_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tlr.values = true := by
  decide +kernel
theorem c2857tl_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c2857tll c2857tlr (by decide +kernel) c2857tll_closed c2857tlr_closed
theorem c2857trl_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857trl.values = true := by
  decide +kernel
theorem c2857trr_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857trr.values = true := by
  decide +kernel
theorem c2857tr_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16323) c2857trl c2857trr (by decide +kernel) c2857trl_closed c2857trr_closed
theorem c2857t_closed : every (GhostNGram.checkLocal c2857M c2857S 1) c2857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2857tl c2857tr (by decide +kernel) c2857tl_closed c2857tr_closed
noncomputable def c2857 : VerifiedNonhalting4 := ⟨c2857M,
  GhostNGram.check_neverHalts c2857M c2857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2857t_closed)⟩
noncomputable def c2858M : Machine 4 := unpackMachine4 9538292477
noncomputable def c2858tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf030f30fcc0c0cf0c033000c303030c3330
noncomputable def c2858tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4031cc30f0cfc33031
noncomputable def c2858tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2858tll c2858tlr
noncomputable def c2858trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbccdc0cb33203370cdf3c400dc034ccd
noncomputable def c2858trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f303c30fcc3c00f300cf03330f00f
noncomputable def c2858tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c2858trl c2858trr
noncomputable def c2858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2858tl c2858tr
noncomputable def c2858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2858t⟩
theorem c2858tll_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tll.values = true := by
  decide +kernel
theorem c2858tlr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tlr.values = true := by
  decide +kernel
theorem c2858tl_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2858tll c2858tlr (by decide +kernel) c2858tll_closed c2858tlr_closed
theorem c2858trl_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858trl.values = true := by
  decide +kernel
theorem c2858trr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858trr.values = true := by
  decide +kernel
theorem c2858tr_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c2858trl c2858trr (by decide +kernel) c2858trl_closed c2858trr_closed
theorem c2858t_closed : every (GhostNGram.checkLocal c2858M c2858S 1) c2858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2858tl c2858tr (by decide +kernel) c2858tl_closed c2858tr_closed
noncomputable def c2858 : VerifiedNonhalting4 := ⟨c2858M,
  GhostNGram.check_neverHalts c2858M c2858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2858t_closed)⟩
noncomputable def c2859M : Machine 4 := unpackMachine4 10837444477
noncomputable def c2859t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f30033c00cc00f300c83032000c0300c003c4000e
noncomputable def c2859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2859t⟩
theorem c2859t_closed : every (GhostNGram.checkLocal c2859M c2859S 2) c2859t.values = true := by
  decide +kernel
noncomputable def c2859 : VerifiedNonhalting4 := ⟨c2859M,
  GhostNGram.check_neverHalts c2859M c2859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2859t_closed)⟩
noncomputable def c2860M : Machine 4 := unpackMachine4 10872644477
noncomputable def c2860t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03f30033c00cc00f300c83032000c0300c003c4003e
noncomputable def c2860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c2860t⟩
theorem c2860t_closed : every (GhostNGram.checkLocal c2860M c2860S 2) c2860t.values = true := by
  decide +kernel
noncomputable def c2860 : VerifiedNonhalting4 := ⟨c2860M,
  GhostNGram.check_neverHalts c2860M c2860S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2860t_closed)⟩
noncomputable def c2861M : Machine 4 := unpackMachine4 14658292477
noncomputable def c2861tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333030cc3c3300ccc00330000c330303c0c30330
noncomputable def c2861tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c30030cc0c30300cfccc0f0f03f3c0f00c
noncomputable def c2861tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c2861tlll c2861tllr
noncomputable def c2861tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c330f0c33c33f30c0cc33330c3cc300f0c
noncomputable def c2861tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c43cf1cf3c4ccf1c03c40cf1c33c7ccf1
noncomputable def c2861tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2861tlrl c2861tlrr
noncomputable def c2861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c2861tll c2861tlr
noncomputable def c2861trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33370ccd3333730cd30337c0cd0c3340ccd
noncomputable def c2861trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c8c032f00c833cdcf334fccdff33733cd
noncomputable def c2861trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c2861trll c2861trlr
noncomputable def c2861trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcbccf200fcb0cf2303cbc0f2033c8ccf2
noncomputable def c2861trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ff333f0c3ff303f300ffc03f0c0fc333f
noncomputable def c2861trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c2861trrl c2861trrr
noncomputable def c2861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c2861trl c2861trr
noncomputable def c2861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c2861tl c2861tr
noncomputable def c2861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2861t⟩
theorem c2861tlll_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tlll.values = true := by
  decide +kernel
theorem c2861tllr_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tllr.values = true := by
  decide +kernel
theorem c2861tll_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c2861tlll c2861tllr (by decide +kernel) c2861tlll_closed c2861tllr_closed
theorem c2861tlrl_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tlrl.values = true := by
  decide +kernel
theorem c2861tlrr_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tlrr.values = true := by
  decide +kernel
theorem c2861tlr_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2861tlrl c2861tlrr (by decide +kernel) c2861tlrl_closed c2861tlrr_closed
theorem c2861tl_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c2861tll c2861tlr (by decide +kernel) c2861tll_closed c2861tlr_closed
theorem c2861trll_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861trll.values = true := by
  decide +kernel
theorem c2861trlr_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861trlr.values = true := by
  decide +kernel
theorem c2861trl_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c2861trll c2861trlr (by decide +kernel) c2861trll_closed c2861trlr_closed
theorem c2861trrl_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861trrl.values = true := by
  decide +kernel
theorem c2861trrr_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861trrr.values = true := by
  decide +kernel
theorem c2861trr_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c2861trrl c2861trrr (by decide +kernel) c2861trrl_closed c2861trrr_closed
theorem c2861tr_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c2861trl c2861trr (by decide +kernel) c2861trl_closed c2861trr_closed
theorem c2861t_closed : every (GhostNGram.checkLocal c2861M c2861S 2) c2861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c2861tl c2861tr (by decide +kernel) c2861tl_closed c2861tr_closed
noncomputable def c2861 : VerifiedNonhalting4 := ⟨c2861M,
  GhostNGram.check_neverHalts c2861M c2861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2861t_closed)⟩
noncomputable def c2862M : Machine 4 := unpackMachine4 14658388477
noncomputable def c2862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c40fdc3f7c0c00c0c3030300f1
noncomputable def c2862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff03f33fcc03cfc8ff2ffc803f
noncomputable def c2862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2862tl c2862tr
noncomputable def c2862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2862t⟩
theorem c2862tl_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tl.values = true := by
  decide +kernel
theorem c2862tr_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862tr.values = true := by
  decide +kernel
theorem c2862t_closed : every (GhostNGram.checkLocal c2862M c2862S 1) c2862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2862tl c2862tr (by decide +kernel) c2862tl_closed c2862tr_closed
noncomputable def c2862 : VerifiedNonhalting4 := ⟨c2862M,
  GhostNGram.check_neverHalts c2862M c2862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2862t_closed)⟩
noncomputable def c2863M : Machine 4 := unpackMachine4 14658396477
noncomputable def c2863tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c80ffd33ff4c0fd0f03000f1333f73ff0ccfc03ff0cfcc00030cc0c33c300cfc0300c
noncomputable def c2863tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33cfccc3f03cff3fc303f0c3fc3300fc33c303c0f3f030300ccf320000f3003cf00f33c3
noncomputable def c2863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c2863tl c2863tr
noncomputable def c2863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2863t⟩
theorem c2863tl_closed : every (GhostNGram.checkLocal c2863M c2863S 2) c2863tl.values = true := by
  decide +kernel
theorem c2863tr_closed : every (GhostNGram.checkLocal c2863M c2863S 2) c2863tr.values = true := by
  decide +kernel
theorem c2863t_closed : every (GhostNGram.checkLocal c2863M c2863S 2) c2863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c2863tl c2863tr (by decide +kernel) c2863tl_closed c2863tr_closed
noncomputable def c2863 : VerifiedNonhalting4 := ⟨c2863M,
  GhostNGram.check_neverHalts c2863M c2863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2863t_closed)⟩
noncomputable def c2864M : Machine 4 := unpackMachine4 15938292477
noncomputable def c2864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7f0c30c7c310c3330c00c3c303030f0c
noncomputable def c2864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f300c03fc0fc0f23337ccdc0cb0f2
noncomputable def c2864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2864tl c2864tr
noncomputable def c2864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2864t⟩
theorem c2864tl_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tl.values = true := by
  decide +kernel
theorem c2864tr_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864tr.values = true := by
  decide +kernel
theorem c2864t_closed : every (GhostNGram.checkLocal c2864M c2864S 1) c2864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2864tl c2864tr (by decide +kernel) c2864tl_closed c2864tr_closed
noncomputable def c2864 : VerifiedNonhalting4 := ⟨c2864M,
  GhostNGram.check_neverHalts c2864M c2864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2864t_closed)⟩
noncomputable def c2865M : Machine 4 := unpackMachine4 15938316477
noncomputable def c2865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c0c00c3c303030c31
noncomputable def c2865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfc03ff337032300f03f
noncomputable def c2865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2865tl c2865tr
noncomputable def c2865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2865t⟩
theorem c2865tl_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tl.values = true := by
  decide +kernel
theorem c2865tr_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865tr.values = true := by
  decide +kernel
theorem c2865t_closed : every (GhostNGram.checkLocal c2865M c2865S 1) c2865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2865tl c2865tr (by decide +kernel) c2865tl_closed c2865tr_closed
noncomputable def c2865 : VerifiedNonhalting4 := ⟨c2865M,
  GhostNGram.check_neverHalts c2865M c2865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2865t_closed)⟩
noncomputable def c2866M : Machine 4 := unpackMachine4 15938396477
noncomputable def c2866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc03fc0c8c03c0fc0f1c3c4c0c00c3c3030c4cfd
noncomputable def c2866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2866t⟩
theorem c2866t_closed : every (GhostNGram.checkLocal c2866M c2866S 1) c2866t.values = true := by
  decide +kernel
noncomputable def c2866 : VerifiedNonhalting4 := ⟨c2866M,
  GhostNGram.check_neverHalts c2866M c2866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2866t_closed)⟩
noncomputable def c2867M : Machine 4 := unpackMachine4 21058260477
noncomputable def c2867t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00cc03f0033403cd300c80031003c430f0000c030300c030000d
noncomputable def c2867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c2867t⟩
theorem c2867t_closed : every (GhostNGram.checkLocal c2867M c2867S 2) c2867t.values = true := by
  decide +kernel
noncomputable def c2867 : VerifiedNonhalting4 := ⟨c2867M,
  GhostNGram.check_neverHalts c2867M c2867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2867t_closed)⟩
noncomputable def c2868M : Machine 4 := unpackMachine4 21058300477
noncomputable def c2868t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc00cc03f00f340fcd300c8300c03cc433f0000c030f00ffc000f1
noncomputable def c2868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2868t⟩
theorem c2868t_closed : every (GhostNGram.checkLocal c2868M c2868S 2) c2868t.values = true := by
  decide +kernel
noncomputable def c2868 : VerifiedNonhalting4 := ⟨c2868M,
  GhostNGram.check_neverHalts c2868M c2868S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2868t_closed)⟩
noncomputable def c2869M : Machine 4 := unpackMachine4 21058316477
noncomputable def c2869tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc803cd300c8cc320c0303c0c000c030f00f3c000f1
noncomputable def c2869tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3fccf0cc03f330fc0f03cc00c0c03cf00f3f03
noncomputable def c2869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c2869tl c2869tr
noncomputable def c2869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c2869t⟩
theorem c2869tl_closed : every (GhostNGram.checkLocal c2869M c2869S 2) c2869tl.values = true := by
  decide +kernel
theorem c2869tr_closed : every (GhostNGram.checkLocal c2869M c2869S 2) c2869tr.values = true := by
  decide +kernel
theorem c2869t_closed : every (GhostNGram.checkLocal c2869M c2869S 2) c2869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c2869tl c2869tr (by decide +kernel) c2869tl_closed c2869tr_closed
noncomputable def c2869 : VerifiedNonhalting4 := ⟨c2869M,
  GhostNGram.check_neverHalts c2869M c2869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2869t_closed)⟩
noncomputable def c2870M : Machine 4 := unpackMachine4 21058340477
noncomputable def c2870t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc03f300cb3003fc3f430fd3c3f403fd3c0f7f031003c430f0000c3f0300c033f03d
noncomputable def c2870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c2870t⟩
theorem c2870t_closed : every (GhostNGram.checkLocal c2870M c2870S 2) c2870t.values = true := by
  decide +kernel
noncomputable def c2870 : VerifiedNonhalting4 := ⟨c2870M,
  GhostNGram.check_neverHalts c2870M c2870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2870t_closed)⟩
noncomputable def c2871M : Machine 4 := unpackMachine4 21058396477
noncomputable def c2871tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf320000c03fd300c8cc320c0303c0c000c030f00f3c000f1
noncomputable def c2871tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cff3fc3300fccc3fcfc0f33c30300f3c0303c0c0fc3
noncomputable def c2871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c2871tl c2871tr
noncomputable def c2871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2871t⟩
theorem c2871tl_closed : every (GhostNGram.checkLocal c2871M c2871S 2) c2871tl.values = true := by
  decide +kernel
theorem c2871tr_closed : every (GhostNGram.checkLocal c2871M c2871S 2) c2871tr.values = true := by
  decide +kernel
theorem c2871t_closed : every (GhostNGram.checkLocal c2871M c2871S 2) c2871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c2871tl c2871tr (by decide +kernel) c2871tl_closed c2871tr_closed
noncomputable def c2871 : VerifiedNonhalting4 := ⟨c2871M,
  GhostNGram.check_neverHalts c2871M c2871S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2871t_closed)⟩
noncomputable def c2872M : Machine 4 := unpackMachine4 22338244477
noncomputable def c2872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ffcf1c0c8c0303c70f100c0c0cf030cf1
noncomputable def c2872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2872t⟩
theorem c2872t_closed : every (GhostNGram.checkLocal c2872M c2872S 1) c2872t.values = true := by
  decide +kernel
noncomputable def c2872 : VerifiedNonhalting4 := ⟨c2872M,
  GhostNGram.check_neverHalts c2872M c2872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2872t_closed)⟩
noncomputable def c2873M : Machine 4 := unpackMachine4 757468477
noncomputable def c2873tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1c3c4fcc3333cccff33ff0cfc0ff0f3c0030f0c0cf00fc0c0c
noncomputable def c2873tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330ffb3fe03fb032c0fb0fe3f343cdcf34ccd3fc7ff1f337fcd
noncomputable def c2873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2873tl c2873tr
noncomputable def c2873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2873t⟩
theorem c2873tl_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tl.values = true := by
  decide +kernel
theorem c2873tr_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873tr.values = true := by
  decide +kernel
theorem c2873t_closed : every (GhostNGram.checkLocal c2873M c2873S 1) c2873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2873tl c2873tr (by decide +kernel) c2873tl_closed c2873tr_closed
noncomputable def c2873 : VerifiedNonhalting4 := ⟨c2873M,
  GhostNGram.check_neverHalts c2873M c2873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2873t_closed)⟩
noncomputable def c2874M : Machine 4 := unpackMachine4 1986292477
noncomputable def c2874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c730c3c33f0c3033c0c00c3030f0c030c
noncomputable def c2874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cb0f230cfccd33c7cf13337032
noncomputable def c2874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2874tl c2874tr
noncomputable def c2874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2874t⟩
theorem c2874tl_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tl.values = true := by
  decide +kernel
theorem c2874tr_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874tr.values = true := by
  decide +kernel
theorem c2874t_closed : every (GhostNGram.checkLocal c2874M c2874S 1) c2874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2874tl c2874tr (by decide +kernel) c2874tl_closed c2874tr_closed
noncomputable def c2874 : VerifiedNonhalting4 := ⟨c2874M,
  GhostNGram.check_neverHalts c2874M c2874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2874t_closed)⟩
noncomputable def c2875M : Machine 4 := unpackMachine4 3266292477
noncomputable def c2875tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc030030cfccc333303ccc0300cf0cc3033030cc0f030000c3303000cc03330
noncomputable def c2875tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c7ccf1033c700f1303c70cf1300c4f30cfcc30330c30c33c30cccc3000f1
noncomputable def c2875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197388) c2875tll c2875tlr
noncomputable def c2875trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf334fccdf33370ccd333343ccdcc337c0cd0c337fcf1cf3c4fcf1303340ccd
noncomputable def c2875trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03fccf2cc0cf300fc33cbc0f2033cb00f2300c800f2303c8ccf2
noncomputable def c2875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c2875trl c2875trr
noncomputable def c2875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c2875tl c2875tr
noncomputable def c2875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2875t⟩
theorem c2875tll_closed : every (GhostNGram.checkLocal c2875M c2875S 2) c2875tll.values = true := by
  decide +kernel
theorem c2875tlr_closed : every (GhostNGram.checkLocal c2875M c2875S 2) c2875tlr.values = true := by
  decide +kernel
theorem c2875tl_closed : every (GhostNGram.checkLocal c2875M c2875S 2) c2875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197388) c2875tll c2875tlr (by decide +kernel) c2875tll_closed c2875tlr_closed
theorem c2875trl_closed : every (GhostNGram.checkLocal c2875M c2875S 2) c2875trl.values = true := by
  decide +kernel
theorem c2875trr_closed : every (GhostNGram.checkLocal c2875M c2875S 2) c2875trr.values = true := by
  decide +kernel
theorem c2875tr_closed : every (GhostNGram.checkLocal c2875M c2875S 2) c2875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c2875trl c2875trr (by decide +kernel) c2875trl_closed c2875trr_closed
theorem c2875t_closed : every (GhostNGram.checkLocal c2875M c2875S 2) c2875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c2875tl c2875tr (by decide +kernel) c2875tl_closed c2875tr_closed
noncomputable def c2875 : VerifiedNonhalting4 := ⟨c2875M,
  GhostNGram.check_neverHalts c2875M c2875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2875t_closed)⟩
noncomputable def c2876M : Machine 4 := unpackMachine4 4546292477
noncomputable def c2876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0f333703203cb30c03c4c0c00c3c300c330f1
noncomputable def c2876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2876t⟩
theorem c2876t_closed : every (GhostNGram.checkLocal c2876M c2876S 1) c2876t.values = true := by
  decide +kernel
noncomputable def c2876 : VerifiedNonhalting4 := ⟨c2876M,
  GhostNGram.check_neverHalts c2876M c2876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2876t_closed)⟩
noncomputable def c2877M : Machine 4 := unpackMachine4 5826292477
noncomputable def c2877tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030ccc030030cfccc333303ccc0300cf0cc3033030cc0f030000c3303000cc03330
noncomputable def c2877tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c4fcf1f33c70cf1333c43cf1c03c7f30c003c7330cf0c30330c3cc300cf1
noncomputable def c2877tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c2877tll c2877tlr
noncomputable def c2877trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c800f23f3343ccdcf337fccd333340ccdc333430cd30337c0cdcc337cccd
noncomputable def c2877trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3f330f0c03cc0f3333cf300f300ccccf2f33c80cf2303cbc0f2c33cb3033
noncomputable def c2877tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c2877trl c2877trr
noncomputable def c2877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c2877tl c2877tr
noncomputable def c2877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2877t⟩
theorem c2877tll_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877tll.values = true := by
  decide +kernel
theorem c2877tlr_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877tlr.values = true := by
  decide +kernel
theorem c2877tl_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c2877tll c2877tlr (by decide +kernel) c2877tll_closed c2877tlr_closed
theorem c2877trl_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877trl.values = true := by
  decide +kernel
theorem c2877trr_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877trr.values = true := by
  decide +kernel
theorem c2877tr_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c2877trl c2877trr (by decide +kernel) c2877trl_closed c2877trr_closed
theorem c2877t_closed : every (GhostNGram.checkLocal c2877M c2877S 2) c2877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c2877tl c2877tr (by decide +kernel) c2877tl_closed c2877tr_closed
noncomputable def c2877 : VerifiedNonhalting4 := ⟨c2877M,
  GhostNGram.check_neverHalts c2877M c2877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2877t_closed)⟩
noncomputable def c2878M : Machine 4 := unpackMachine4 8386292477
noncomputable def c2878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f03c8c3300cb0f13337032cc30c0c0c3000c00c3c30c0300f1
noncomputable def c2878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2878t⟩
theorem c2878t_closed : every (GhostNGram.checkLocal c2878M c2878S 1) c2878t.values = true := by
  decide +kernel
noncomputable def c2878 : VerifiedNonhalting4 := ⟨c2878M,
  GhostNGram.check_neverHalts c2878M c2878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2878t_closed)⟩
noncomputable def c2879M : Machine 4 := unpackMachine4 9666292477
noncomputable def c2879tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300f1f0c3000f1c0c33f00c00c30c30ccc030f0300c030c030000c30030f00c0f00c
noncomputable def c2879tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300fc03cb3033f00cb30cd300c800f2c0037f0f10003730f1f03c430f13c3c430cd
noncomputable def c2879t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2879tl c2879tr
noncomputable def c2879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2879t⟩
theorem c2879tl_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879tl.values = true := by
  decide +kernel
theorem c2879tr_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879tr.values = true := by
  decide +kernel
theorem c2879t_closed : every (GhostNGram.checkLocal c2879M c2879S 2) c2879t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2879tl c2879tr (by decide +kernel) c2879tl_closed c2879tr_closed
noncomputable def c2879 : VerifiedNonhalting4 := ⟨c2879M,
  GhostNGram.check_neverHalts c2879M c2879S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2879t_closed)⟩
noncomputable def c2880M : Machine 4 := unpackMachine4 12226292477
noncomputable def c2880tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf0cc03330c0cc3fc3000cc0c330cf0c3f0300f0c33030000c030303c0c0fc30
noncomputable def c2880tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c30c0cc33030c3f030030c30c30300c3c030f0f03ccc3f3303f3c03c0c
noncomputable def c2880tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209712) c2880tlll c2880tllr
noncomputable def c2880tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccf10f3c70cf1c03c40cf1333c4cf0cf3c300f0c3cc33f30cc3c3000f1
noncomputable def c2880tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ccd33337f0cdcc334f0cd03334c0cdf033400cd3f3c7fcf1c033430cd
noncomputable def c2880tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c2880tlrl c2880tlrr
noncomputable def c2880tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c2880tll c2880tlr
noncomputable def c2880trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cb00f230cc8cc32f30cbc332300c833cdccf34fccd0f3373ccdff337c032
noncomputable def c2880trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3033cc0ccc033000cf0033f00cfccf200fcb0cf2f03c80cf2333cb03f2
noncomputable def c2880trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c2880trll c2880trlr
noncomputable def c2880trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ff003c000fcc3cf3cf3c003fcc33cf0cf0c33fc0cc0c33330cf3333
noncomputable def c2880trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cf0f33c330f00c3f030fccc3fcc0f0f03f0c0fcc03c0c0f3303f3c0f
noncomputable def c2880trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c2880trrl c2880trrr
noncomputable def c2880tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c2880trl c2880trr
noncomputable def c2880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249037) c2880tl c2880tr
noncomputable def c2880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2880t⟩
theorem c2880tlll_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tlll.values = true := by
  decide +kernel
theorem c2880tllr_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tllr.values = true := by
  decide +kernel
theorem c2880tll_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209712) c2880tlll c2880tllr (by decide +kernel) c2880tlll_closed c2880tllr_closed
theorem c2880tlrl_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tlrl.values = true := by
  decide +kernel
theorem c2880tlrr_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tlrr.values = true := by
  decide +kernel
theorem c2880tlr_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c2880tlrl c2880tlrr (by decide +kernel) c2880tlrl_closed c2880tlrr_closed
theorem c2880tl_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c2880tll c2880tlr (by decide +kernel) c2880tll_closed c2880tlr_closed
theorem c2880trll_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880trll.values = true := by
  decide +kernel
theorem c2880trlr_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880trlr.values = true := by
  decide +kernel
theorem c2880trl_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c2880trll c2880trlr (by decide +kernel) c2880trll_closed c2880trlr_closed
theorem c2880trrl_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880trrl.values = true := by
  decide +kernel
theorem c2880trrr_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880trrr.values = true := by
  decide +kernel
theorem c2880trr_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c2880trrl c2880trrr (by decide +kernel) c2880trrl_closed c2880trrr_closed
theorem c2880tr_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c2880trl c2880trr (by decide +kernel) c2880trl_closed c2880trr_closed
theorem c2880t_closed : every (GhostNGram.checkLocal c2880M c2880S 2) c2880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249037) c2880tl c2880tr (by decide +kernel) c2880tl_closed c2880tr_closed
noncomputable def c2880 : VerifiedNonhalting4 := ⟨c2880M,
  GhostNGram.check_neverHalts c2880M c2880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2880t_closed)⟩
noncomputable def c2881M : Machine 4 := unpackMachine4 14786292477
noncomputable def c2881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3f333703203cb30c03c4c0c00c3c300c330f1
noncomputable def c2881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2881t⟩
theorem c2881t_closed : every (GhostNGram.checkLocal c2881M c2881S 1) c2881t.values = true := by
  decide +kernel
noncomputable def c2881 : VerifiedNonhalting4 := ⟨c2881M,
  GhostNGram.check_neverHalts c2881M c2881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2881t_closed)⟩
noncomputable def c2882M : Machine 4 := unpackMachine4 16066292477
noncomputable def c2882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f0cfc3030c00c3c30303330c
noncomputable def c2882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff0f230cf032c3c4ccdf3340f2
noncomputable def c2882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2882tl c2882tr
noncomputable def c2882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2882t⟩
theorem c2882tl_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tl.values = true := by
  decide +kernel
theorem c2882tr_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882tr.values = true := by
  decide +kernel
theorem c2882t_closed : every (GhostNGram.checkLocal c2882M c2882S 1) c2882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2882tl c2882tr (by decide +kernel) c2882tl_closed c2882tr_closed
noncomputable def c2882 : VerifiedNonhalting4 := ⟨c2882M,
  GhostNGram.check_neverHalts c2882M c2882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2882t_closed)⟩
noncomputable def c2883M : Machine 4 := unpackMachine4 17346292477
noncomputable def c2883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13c33f0c03c430c00c3c30303330c
noncomputable def c2883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0cc0f2f337032f0cb0f2
noncomputable def c2883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2883tl c2883tr
noncomputable def c2883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2883t⟩
theorem c2883tl_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tl.values = true := by
  decide +kernel
theorem c2883tr_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883tr.values = true := by
  decide +kernel
theorem c2883t_closed : every (GhostNGram.checkLocal c2883M c2883S 1) c2883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2883tl c2883tr (by decide +kernel) c2883tl_closed c2883tr_closed
noncomputable def c2883 : VerifiedNonhalting4 := ⟨c2883M,
  GhostNGram.check_neverHalts c2883M c2883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2883t_closed)⟩
noncomputable def c2884M : Machine 4 := unpackMachine4 18626292477
noncomputable def c2884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f0cfc3030c00c3c30303330c
noncomputable def c2884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc33f0cc0f23337ccdc0cb0f2
noncomputable def c2884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2884tl c2884tr
noncomputable def c2884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2884t⟩
theorem c2884tl_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884tl.values = true := by
  decide +kernel
theorem c2884tr_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884tr.values = true := by
  decide +kernel
theorem c2884t_closed : every (GhostNGram.checkLocal c2884M c2884S 1) c2884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2884tl c2884tr (by decide +kernel) c2884tl_closed c2884tr_closed
noncomputable def c2884 : VerifiedNonhalting4 := ⟨c2884M,
  GhostNGram.check_neverHalts c2884M c2884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2884t_closed)⟩
noncomputable def c2885M : Machine 4 := unpackMachine4 22466292477
noncomputable def c2885tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c30c30c0c030f330fccc0030c0ccc0c330f0cc00330000c0f030c0cc33330
noncomputable def c2885tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf13f3c7ccf1c33c4ccf10f3c400f1c03c4f30c0cc33330cfcc300cf1
noncomputable def c2885tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c2885tll c2885tlr
noncomputable def c2885trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f337fccd0f334cccdf33373ccd0333430cdcc334c0cd0033700cdf03370ccd
noncomputable def c2885trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333fcccfc303ff33cb3033cc0fc0cf2c33c8c0f2003cb00f2f03c8ccf2
noncomputable def c2885tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c2885trl c2885trr
noncomputable def c2885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c2885tl c2885tr
noncomputable def c2885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2885t⟩
theorem c2885tll_closed : every (GhostNGram.checkLocal c2885M c2885S 2) c2885tll.values = true := by
  decide +kernel
theorem c2885tlr_closed : every (GhostNGram.checkLocal c2885M c2885S 2) c2885tlr.values = true := by
  decide +kernel
theorem c2885tl_closed : every (GhostNGram.checkLocal c2885M c2885S 2) c2885tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c2885tll c2885tlr (by decide +kernel) c2885tll_closed c2885tlr_closed
theorem c2885trl_closed : every (GhostNGram.checkLocal c2885M c2885S 2) c2885trl.values = true := by
  decide +kernel
theorem c2885trr_closed : every (GhostNGram.checkLocal c2885M c2885S 2) c2885trr.values = true := by
  decide +kernel
theorem c2885tr_closed : every (GhostNGram.checkLocal c2885M c2885S 2) c2885tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c2885trl c2885trr (by decide +kernel) c2885trl_closed c2885trr_closed
theorem c2885t_closed : every (GhostNGram.checkLocal c2885M c2885S 2) c2885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c2885tl c2885tr (by decide +kernel) c2885tl_closed c2885tr_closed
noncomputable def c2885 : VerifiedNonhalting4 := ⟨c2885M,
  GhostNGram.check_neverHalts c2885M c2885S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2885t_closed)⟩
noncomputable def c2886M : Machine 4 := unpackMachine4 709508477
noncomputable def c2886t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330c3b30ec0cb3f1333700ec3c4ccc03c40f000c3c3030303f1
noncomputable def c2886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2886t⟩
theorem c2886t_closed : every (GhostNGram.checkLocal c2886M c2886S 1) c2886t.values = true := by
  decide +kernel
noncomputable def c2886 : VerifiedNonhalting4 := ⟨c2886M,
  GhostNGram.check_neverHalts c2886M c2886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2886t_closed)⟩
noncomputable def c2887M : Machine 4 := unpackMachine4 712708477
noncomputable def c2887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0320c3b30e03c70f100c3c303030ccd
noncomputable def c2887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2887t⟩
theorem c2887t_closed : every (GhostNGram.checkLocal c2887M c2887S 1) c2887t.values = true := by
  decide +kernel
noncomputable def c2887 : VerifiedNonhalting4 := ⟨c2887M,
  GhostNGram.check_neverHalts c2887M c2887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2887t_closed)⟩
noncomputable def c2888M : Machine 4 := unpackMachine4 719108477
noncomputable def c2888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3303cf0320c3b30e03c70f100c3c303030ccd
noncomputable def c2888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2888t⟩
theorem c2888t_closed : every (GhostNGram.checkLocal c2888M c2888S 1) c2888t.values = true := by
  decide +kernel
noncomputable def c2888 : VerifiedNonhalting4 := ⟨c2888M,
  GhostNGram.check_neverHalts c2888M c2888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2888t_closed)⟩
noncomputable def c2889M : Machine 4 := unpackMachine4 725508477
noncomputable def c2889tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xadb49aa0078b6d26a8000a3b49aa00788ed26a855623b49aa1558800050c000a3b4943000036d2180000000006014748000180000a0001430002b6d250c
noncomputable def c2889tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3da4db452aab6936d140005a4d7152a8e000ec962a38003b255562db494d0000000328101e23b494d15588ed253401e2db494d00005a43281
noncomputable def c2889tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1466923034280) c2889tll c2889tlr
noncomputable def c2889trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b150076aca015526dab2800049b691e015401dab28f150076aca015401da478f15007691e01540000e0ab150000382000126b8e0ab15007691e
noncomputable def c2889trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaaada4d8db8aab693636c003da4d8bb2aaa000e36e2aa80038dbac5526da558aa38000483ac5526dab2805549b69563c5526da55a2a38000483
noncomputable def c2889tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036506589898) c2889trl c2889trr
noncomputable def c2889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382325144389) c2889tl c2889tr
noncomputable def c2889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x126d803b36d21da569340018000), (unpackWindows 12 3 5 0x8aaa555555880f1ac5478a805545472a8e001c0028000), c2889t⟩
theorem c2889tll_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tll.values = true := by
  decide +kernel
theorem c2889tlr_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tlr.values = true := by
  decide +kernel
theorem c2889tl_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1466923034280) c2889tll c2889tlr (by decide +kernel) c2889tll_closed c2889tlr_closed
theorem c2889trl_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889trl.values = true := by
  decide +kernel
theorem c2889trr_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889trr.values = true := by
  decide +kernel
theorem c2889tr_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036506589898) c2889trl c2889trr (by decide +kernel) c2889trl_closed c2889trr_closed
theorem c2889t_closed : every (GhostNGram.checkLocal c2889M c2889S 2) c2889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382325144389) c2889tl c2889tr (by decide +kernel) c2889tl_closed c2889tr_closed
noncomputable def c2889 : VerifiedNonhalting4 := ⟨c2889M,
  GhostNGram.check_neverHalts c2889M c2889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2889t_closed)⟩
noncomputable def c2890M : Machine 4 := unpackMachine4 731908477
noncomputable def c2890tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7b8e318e001ef58e2b20adb80038e001ee01c638007b8e38ac8000000006014748000180000a000143007bc638ac8
noncomputable def c2890tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3d631c5d015a01c71740038e31c5d000f18c7174000000328101ef58c638007be2b18e001ef1c56380aa38003c25
noncomputable def c2890tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33225382112) c2890tll c2890tlr
noncomputable def c2890trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x563891e00011c49c58055007891e000118e24780004712382000f1c57174055000038200018938e080005712382
noncomputable def c2890trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3e2b8bcb000e38e2f2c003c638bcb000f58e2f2c003c712bbb000a3c49aa80028e389362a8e000120c0568078bcb
noncomputable def c2890tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 103516446) c2890trl c2890trr
noncomputable def c2890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1043012701) c2890tl c2890tr
noncomputable def c2890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x315c56388c7038e003c47158e258ac6b18c6311c6201c40018000), (unpackWindows 6 3 5 0x5680aa2a8e001c0028000), c2890t⟩
theorem c2890tll_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890tll.values = true := by
  decide +kernel
theorem c2890tlr_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890tlr.values = true := by
  decide +kernel
theorem c2890tl_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33225382112) c2890tll c2890tlr (by decide +kernel) c2890tll_closed c2890tlr_closed
theorem c2890trl_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890trl.values = true := by
  decide +kernel
theorem c2890trr_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890trr.values = true := by
  decide +kernel
theorem c2890tr_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 103516446) c2890trl c2890trr (by decide +kernel) c2890trl_closed c2890trr_closed
theorem c2890t_closed : every (GhostNGram.checkLocal c2890M c2890S 2) c2890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1043012701) c2890tl c2890tr (by decide +kernel) c2890tl_closed c2890tr_closed
noncomputable def c2890 : VerifiedNonhalting4 := ⟨c2890M,
  GhostNGram.check_neverHalts c2890M c2890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2890t_closed)⟩
noncomputable def c2891M : Machine 4 := unpackMachine4 741508477
noncomputable def c2891tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333ff03033c0c33c3cf000c0c30f0c0ff0
noncomputable def c2891tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cdc334ccdf3370f13f33fcc03c40cd
noncomputable def c2891tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2891tll c2891tlr
noncomputable def c2891trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33e3ccbf32c0f83323f37fcdc0cb332
noncomputable def c2891trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff333cfcf33fcf3fe3cfbf3ec3f8c33
noncomputable def c2891tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2891trl c2891trr
noncomputable def c2891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2891tl c2891tr
noncomputable def c2891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2891t⟩
theorem c2891tll_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tll.values = true := by
  decide +kernel
theorem c2891tlr_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tlr.values = true := by
  decide +kernel
theorem c2891tl_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2891tll c2891tlr (by decide +kernel) c2891tll_closed c2891tlr_closed
theorem c2891trl_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891trl.values = true := by
  decide +kernel
theorem c2891trr_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891trr.values = true := by
  decide +kernel
theorem c2891tr_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2891trl c2891trr (by decide +kernel) c2891trl_closed c2891trr_closed
theorem c2891t_closed : every (GhostNGram.checkLocal c2891M c2891S 1) c2891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2891tl c2891tr (by decide +kernel) c2891tl_closed c2891tr_closed
noncomputable def c2891 : VerifiedNonhalting4 := ⟨c2891M,
  GhostNGram.check_neverHalts c2891M c2891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2891t_closed)⟩
noncomputable def c2892M : Machine 4 := unpackMachine4 744708477
noncomputable def c2892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ccf3efcf833ef337032ccfbcf1c3c4cf1f030030f0c0c0c03c4ccd
noncomputable def c2892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2892t⟩
theorem c2892t_closed : every (GhostNGram.checkLocal c2892M c2892S 1) c2892t.values = true := by
  decide +kernel
noncomputable def c2892 : VerifiedNonhalting4 := ⟨c2892M,
  GhostNGram.check_neverHalts c2892M c2892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2892t_closed)⟩
noncomputable def c2893M : Machine 4 := unpackMachine4 751108477
noncomputable def c2893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333ccf3e0cfb33efcfbccdc3c4ccdf030030f0c0c0c03c7032
noncomputable def c2893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2893t⟩
theorem c2893t_closed : every (GhostNGram.checkLocal c2893M c2893S 1) c2893t.values = true := by
  decide +kernel
noncomputable def c2893 : VerifiedNonhalting4 := ⟨c2893M,
  GhostNGram.check_neverHalts c2893M c2893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2893t_closed)⟩
noncomputable def c2894M : Machine 4 := unpackMachine4 757508477
noncomputable def c2894tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcf00c0333cf0333c03cf03f3c0f0f0fc3c030f0000c0f030cc3c00cf0
noncomputable def c2894tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333f10c33403f1ff33000f10cfc43ccccf3300ccc3c333f0cc33330fccc
noncomputable def c2894tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c2894tll c2894tlr
noncomputable def c2894trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c03e00cfb3f3203cc83f32300f8f3cdfcf3433cd00f34c3cdccf34c032
noncomputable def c2894trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f33cfcfff3ecfcf8ff3ecc0cccf3ef3cf80f3e30cfbc33ec3cf83f3e
noncomputable def c2894tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197438) c2894trl c2894trr
noncomputable def c2894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c2894tl c2894tr
noncomputable def c2894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 6 3 2 0xfcfcc3300), c2894t⟩
theorem c2894tll_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894tll.values = true := by
  decide +kernel
theorem c2894tlr_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894tlr.values = true := by
  decide +kernel
theorem c2894tl_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c2894tll c2894tlr (by decide +kernel) c2894tll_closed c2894tlr_closed
theorem c2894trl_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894trl.values = true := by
  decide +kernel
theorem c2894trr_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894trr.values = true := by
  decide +kernel
theorem c2894tr_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197438) c2894trl c2894trr (by decide +kernel) c2894trl_closed c2894trr_closed
theorem c2894t_closed : every (GhostNGram.checkLocal c2894M c2894S 2) c2894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c2894tl c2894tr (by decide +kernel) c2894tl_closed c2894tr_closed
noncomputable def c2894 : VerifiedNonhalting4 := ⟨c2894M,
  GhostNGram.check_neverHalts c2894M c2894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2894t_closed)⟩
noncomputable def c2895M : Machine 4 := unpackMachine4 3266316477
noncomputable def c2895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc3f03230cc30f03c70f100c3c303030ccd
noncomputable def c2895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2895t⟩
theorem c2895t_closed : every (GhostNGram.checkLocal c2895M c2895S 1) c2895t.values = true := by
  decide +kernel
noncomputable def c2895 : VerifiedNonhalting4 := ⟨c2895M,
  GhostNGram.check_neverHalts c2895M c2895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2895t_closed)⟩
noncomputable def c2896M : Machine 4 := unpackMachine4 4546316477
noncomputable def c2896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f30f03c8c33303f0f13334c0c00c3c3003c7032
noncomputable def c2896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2896t⟩
theorem c2896t_closed : every (GhostNGram.checkLocal c2896M c2896S 1) c2896t.values = true := by
  decide +kernel
noncomputable def c2896 : VerifiedNonhalting4 := ⟨c2896M,
  GhostNGram.check_neverHalts c2896M c2896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2896t_closed)⟩
noncomputable def c2897M : Machine 4 := unpackMachine4 5826316477
noncomputable def c2897t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fcc3f03230cc0f303c70f100c3c303030ccd
noncomputable def c2897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2897t⟩
theorem c2897t_closed : every (GhostNGram.checkLocal c2897M c2897S 1) c2897t.values = true := by
  decide +kernel
noncomputable def c2897 : VerifiedNonhalting4 := ⟨c2897M,
  GhostNGram.check_neverHalts c2897M c2897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2897t_closed)⟩
noncomputable def c2898M : Machine 4 := unpackMachine4 8386316477
noncomputable def c2898tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x14935c54004b6318d0001318c63400000003281000a3a49aa0004d24d8b8000000006014748000180000a0001430004c9b18d0
noncomputable def c2898tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55007491f000126b920c0003634483000118d120c0550000382000126c68940003631a25000118c6894aa38000483
noncomputable def c2898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731083979301) c2898tl c2898tr
noncomputable def c2898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xe83a4a318b631936349340018000), (unpackWindows 4 3 5 0x154551c0028000), c2898t⟩
theorem c2898tl_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898tl.values = true := by
  decide +kernel
theorem c2898tr_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898tr.values = true := by
  decide +kernel
theorem c2898t_closed : every (GhostNGram.checkLocal c2898M c2898S 2) c2898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731083979301) c2898tl c2898tr (by decide +kernel) c2898tl_closed c2898tr_closed
noncomputable def c2898 : VerifiedNonhalting4 := ⟨c2898M,
  GhostNGram.check_neverHalts c2898M c2898S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2898t_closed)⟩
noncomputable def c2899M : Machine 4 := unpackMachine4 16066316477
noncomputable def c2899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cfcc33f3370320cffcf1c3c4cf1f030030f0c0c0c03c4ccd
noncomputable def c2899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2899t⟩
theorem c2899t_closed : every (GhostNGram.checkLocal c2899M c2899S 1) c2899t.values = true := by
  decide +kernel
noncomputable def c2899 : VerifiedNonhalting4 := ⟨c2899M,
  GhostNGram.check_neverHalts c2899M c2899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2899t_closed)⟩
noncomputable def c2900M : Machine 4 := unpackMachine4 17346316477
noncomputable def c2900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccdc0c80f100c3c3030330f1
noncomputable def c2900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3ff3c8c33f0cc33f
noncomputable def c2900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2900tl c2900tr
noncomputable def c2900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2900t⟩
theorem c2900tl_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tl.values = true := by
  decide +kernel
theorem c2900tr_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900tr.values = true := by
  decide +kernel
theorem c2900t_closed : every (GhostNGram.checkLocal c2900M c2900S 1) c2900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2900tl c2900tr (by decide +kernel) c2900tl_closed c2900tr_closed
noncomputable def c2900 : VerifiedNonhalting4 := ⟨c2900M,
  GhostNGram.check_neverHalts c2900M c2900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2900t_closed)⟩
noncomputable def c2901M : Machine 4 := unpackMachine4 18626316477
noncomputable def c2901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cffcf330cccf30cffccdc3c4ccdf030030f0c0c0c03c7032
noncomputable def c2901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2901t⟩
theorem c2901t_closed : every (GhostNGram.checkLocal c2901M c2901S 1) c2901t.values = true := by
  decide +kernel
noncomputable def c2901 : VerifiedNonhalting4 := ⟨c2901M,
  GhostNGram.check_neverHalts c2901M c2901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2901t_closed)⟩
noncomputable def c2902M : Machine 4 := unpackMachine4 21186316477
noncomputable def c2902tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x149b5c54004b6318d0001318c63400000003281000a3a4daa0004d26d8b8000000006014748000180000a0001430004cdb18d0
noncomputable def c2902tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55007499f000136b920c0003634483000118d120c0550000382000136c68940003631a25000118c6894aa38000483
noncomputable def c2902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 731083979301) c2902tl c2902tr
noncomputable def c2902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xe83a4e318b6319b6349b40018000), (unpackWindows 4 3 5 0x154551c0028000), c2902t⟩
theorem c2902tl_closed : every (GhostNGram.checkLocal c2902M c2902S 2) c2902tl.values = true := by
  decide +kernel
theorem c2902tr_closed : every (GhostNGram.checkLocal c2902M c2902S 2) c2902tr.values = true := by
  decide +kernel
theorem c2902t_closed : every (GhostNGram.checkLocal c2902M c2902S 2) c2902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 731083979301) c2902tl c2902tr (by decide +kernel) c2902tl_closed c2902tr_closed
noncomputable def c2902 : VerifiedNonhalting4 := ⟨c2902M,
  GhostNGram.check_neverHalts c2902M c2902S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2902t_closed)⟩
noncomputable def c2903M : Machine 4 := unpackMachine4 22466316477
noncomputable def c2903tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f0fcfc0fcf0ff3c033f03c3c3f0f0000c0f0300c3c03cf0
noncomputable def c2903tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c43f0c3fc33ff0c0cc30f30c3ffc3fff00c033f30c
noncomputable def c2903tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c2903tlll c2903tllr
noncomputable def c2903tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcccdf333430cdcc3340ccdff3c4c0cd0f3c73cf13f3c7c0cd
noncomputable def c2903tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3433cdccf34f3cd00f34c3cdcf334fccdff337c3cd
noncomputable def c2903tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c2903tlrl c2903tlrr
noncomputable def c2903tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2903tll c2903tlr
noncomputable def c2903trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf2f33c8c032303cbc0f2cff34ffcd33f37cfcd0ff37ffcd
noncomputable def c2903trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf33333cccff333cc0cc0333f0fc8cff2f3fc83333
noncomputable def c2903trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c2903trll c2903trlr
noncomputable def c2903trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33ffccffc33f0ccff333fcc0fc033fcfcccff33ffcccc33f
noncomputable def c2903trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffff30ffcf3ff33ffcfcfcff3f33cffcf3f0fcffff3f
noncomputable def c2903trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3903) c2903trrl c2903trrr
noncomputable def c2903tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16179) c2903trl c2903trr
noncomputable def c2903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2903tl c2903tr
noncomputable def c2903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c2903t⟩
theorem c2903tlll_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tlll.values = true := by
  decide +kernel
theorem c2903tllr_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tllr.values = true := by
  decide +kernel
theorem c2903tll_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c2903tlll c2903tllr (by decide +kernel) c2903tlll_closed c2903tllr_closed
theorem c2903tlrl_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tlrl.values = true := by
  decide +kernel
theorem c2903tlrr_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tlrr.values = true := by
  decide +kernel
theorem c2903tlr_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c2903tlrl c2903tlrr (by decide +kernel) c2903tlrl_closed c2903tlrr_closed
theorem c2903tl_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2903tll c2903tlr (by decide +kernel) c2903tll_closed c2903tlr_closed
theorem c2903trll_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903trll.values = true := by
  decide +kernel
theorem c2903trlr_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903trlr.values = true := by
  decide +kernel
theorem c2903trl_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c2903trll c2903trlr (by decide +kernel) c2903trll_closed c2903trlr_closed
theorem c2903trrl_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903trrl.values = true := by
  decide +kernel
theorem c2903trrr_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903trrr.values = true := by
  decide +kernel
theorem c2903trr_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3903) c2903trrl c2903trrr (by decide +kernel) c2903trrl_closed c2903trrr_closed
theorem c2903tr_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16179) c2903trl c2903trr (by decide +kernel) c2903trl_closed c2903trr_closed
theorem c2903t_closed : every (GhostNGram.checkLocal c2903M c2903S 2) c2903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2903tl c2903tr (by decide +kernel) c2903tl_closed c2903tr_closed
noncomputable def c2903 : VerifiedNonhalting4 := ⟨c2903M,
  GhostNGram.check_neverHalts c2903M c2903S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2903t_closed)⟩
noncomputable def c2904M : Machine 4 := unpackMachine4 757548477
noncomputable def c2904tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c2904tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4fccf3303cccf33fcc
noncomputable def c2904tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2904tll c2904tlr
noncomputable def c2904trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303e3ff7ffdc0c83fdffc4cfdf3f73fd
noncomputable def c2904trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33cff8ffefffbcfe03fb0fe33f83fe
noncomputable def c2904tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2904trl c2904trr
noncomputable def c2904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2904tl c2904tr
noncomputable def c2904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2904t⟩
theorem c2904tll_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tll.values = true := by
  decide +kernel
theorem c2904tlr_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tlr.values = true := by
  decide +kernel
theorem c2904tl_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2904tll c2904tlr (by decide +kernel) c2904tll_closed c2904tlr_closed
theorem c2904trl_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904trl.values = true := by
  decide +kernel
theorem c2904trr_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904trr.values = true := by
  decide +kernel
theorem c2904tr_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2904trl c2904trr (by decide +kernel) c2904trl_closed c2904trr_closed
theorem c2904t_closed : every (GhostNGram.checkLocal c2904M c2904S 1) c2904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2904tl c2904tr (by decide +kernel) c2904tl_closed c2904tr_closed
noncomputable def c2904 : VerifiedNonhalting4 := ⟨c2904M,
  GhostNGram.check_neverHalts c2904M c2904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2904t_closed)⟩
noncomputable def c2905M : Machine 4 := unpackMachine4 709572477
noncomputable def c2905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce30cc032c3c4cfdc0c83cccf3000c00c3c3030300f1
noncomputable def c2905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2905t⟩
theorem c2905t_closed : every (GhostNGram.checkLocal c2905M c2905S 1) c2905t.values = true := by
  decide +kernel
noncomputable def c2905 : VerifiedNonhalting4 := ⟨c2905M,
  GhostNGram.check_neverHalts c2905M c2905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2905t_closed)⟩
noncomputable def c2906M : Machine 4 := unpackMachine4 712772477
noncomputable def c2906tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc00f000c0c30f0c30f0
noncomputable def c2906tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ff3003103c73cc3333ccc0f30fcc
noncomputable def c2906tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2906tll c2906tlr
noncomputable def c2906trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f403dcfc4ff1ffc40fd
noncomputable def c2906trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3383cecf3b00e3ff7ffdc0c80ce
noncomputable def c2906tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2906trl c2906trr
noncomputable def c2906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2906tl c2906tr
noncomputable def c2906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2906t⟩
theorem c2906tll_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tll.values = true := by
  decide +kernel
theorem c2906tlr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tlr.values = true := by
  decide +kernel
theorem c2906tl_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2906tll c2906tlr (by decide +kernel) c2906tll_closed c2906tlr_closed
theorem c2906trl_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906trl.values = true := by
  decide +kernel
theorem c2906trr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906trr.values = true := by
  decide +kernel
theorem c2906tr_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2906trl c2906trr (by decide +kernel) c2906trl_closed c2906trr_closed
theorem c2906t_closed : every (GhostNGram.checkLocal c2906M c2906S 1) c2906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2906tl c2906tr (by decide +kernel) c2906tl_closed c2906tr_closed
noncomputable def c2906 : VerifiedNonhalting4 := ⟨c2906M,
  GhostNGram.check_neverHalts c2906M c2906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2906t_closed)⟩
noncomputable def c2907M : Machine 4 := unpackMachine4 715972477
noncomputable def c2907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xce30cf03233f4032003b3cc03c4c0c00c3c300f330f1
noncomputable def c2907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2907t⟩
theorem c2907t_closed : every (GhostNGram.checkLocal c2907M c2907S 1) c2907t.values = true := by
  decide +kernel
noncomputable def c2907 : VerifiedNonhalting4 := ⟨c2907M,
  GhostNGram.check_neverHalts c2907M c2907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2907t_closed)⟩
noncomputable def c2908M : Machine 4 := unpackMachine4 728772477
noncomputable def c2908tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3330ff0ffc0c0cf3c03f000c3c3033c33f0
noncomputable def c2908tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31f0c4331ccc7fcc0f333cc3f30c31
noncomputable def c2908tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c2908tll c2908tlr
noncomputable def c2908trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdffc4cfdf3f73f103c70f10fc4ff1
noncomputable def c2908trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c3383cecf3b00e3ff7ffdc0c80ce
noncomputable def c2908tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2908trl c2908trr
noncomputable def c2908t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2908tl c2908tr
noncomputable def c2908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2908t⟩
theorem c2908tll_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tll.values = true := by
  decide +kernel
theorem c2908tlr_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tlr.values = true := by
  decide +kernel
theorem c2908tl_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c2908tll c2908tlr (by decide +kernel) c2908tll_closed c2908tlr_closed
theorem c2908trl_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908trl.values = true := by
  decide +kernel
theorem c2908trr_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908trr.values = true := by
  decide +kernel
theorem c2908tr_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2908trl c2908trr (by decide +kernel) c2908trl_closed c2908trr_closed
theorem c2908t_closed : every (GhostNGram.checkLocal c2908M c2908S 1) c2908t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2908tl c2908tr (by decide +kernel) c2908tl_closed c2908tr_closed
noncomputable def c2908 : VerifiedNonhalting4 := ⟨c2908M,
  GhostNGram.check_neverHalts c2908M c2908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2908t_closed)⟩
noncomputable def c2909M : Machine 4 := unpackMachine4 731972477
noncomputable def c2909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133f4fccff300f1f0303cc00c3c3030333cc
noncomputable def c2909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf0ce30cccf33ccbf32c0c8332ccc80ce
noncomputable def c2909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2909tl c2909tr
noncomputable def c2909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2909t⟩
theorem c2909tl_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909tl.values = true := by
  decide +kernel
theorem c2909tr_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909tr.values = true := by
  decide +kernel
theorem c2909t_closed : every (GhostNGram.checkLocal c2909M c2909S 1) c2909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2909tl c2909tr (by decide +kernel) c2909tl_closed c2909tr_closed
noncomputable def c2909 : VerifiedNonhalting4 := ⟨c2909M,
  GhostNGram.check_neverHalts c2909M c2909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2909t_closed)⟩
noncomputable def c2910M : Machine 4 := unpackMachine4 735172477
noncomputable def c2910tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc3cf000c3c3033c03f0
noncomputable def c2910tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4fccf3303cccf33fcc
noncomputable def c2910tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c2910tll c2910tlr
noncomputable def c2910trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e3ff7ffdc0c83fdffc4cfdf3f73fd
noncomputable def c2910trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc33c3383cecf3bc33
noncomputable def c2910tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2910trl c2910trr
noncomputable def c2910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2910tl c2910tr
noncomputable def c2910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2910t⟩
theorem c2910tll_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tll.values = true := by
  decide +kernel
theorem c2910tlr_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tlr.values = true := by
  decide +kernel
theorem c2910tl_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c2910tll c2910tlr (by decide +kernel) c2910tll_closed c2910tlr_closed
theorem c2910trl_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910trl.values = true := by
  decide +kernel
theorem c2910trr_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910trr.values = true := by
  decide +kernel
theorem c2910tr_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2910trl c2910trr (by decide +kernel) c2910trl_closed c2910trr_closed
theorem c2910t_closed : every (GhostNGram.checkLocal c2910M c2910S 1) c2910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2910tl c2910tr (by decide +kernel) c2910tl_closed c2910tr_closed
noncomputable def c2910 : VerifiedNonhalting4 := ⟨c2910M,
  GhostNGram.check_neverHalts c2910M c2910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2910t_closed)⟩
noncomputable def c2911M : Machine 4 := unpackMachine4 741572477
noncomputable def c2911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfe30cf0f133f70320f333cc00c3c3030300f1
noncomputable def c2911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2911t⟩
theorem c2911t_closed : every (GhostNGram.checkLocal c2911M c2911S 1) c2911t.values = true := by
  decide +kernel
noncomputable def c2911 : VerifiedNonhalting4 := ⟨c2911M,
  GhostNGram.check_neverHalts c2911M c2911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2911t_closed)⟩
noncomputable def c2912M : Machine 4 := unpackMachine4 744772477
noncomputable def c2912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc03e03f8cfdc3c4c3dc0c8c310f333cc0330030f0c0c0cc3300f1
noncomputable def c2912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2912t⟩
theorem c2912t_closed : every (GhostNGram.checkLocal c2912M c2912S 1) c2912t.values = true := by
  decide +kernel
noncomputable def c2912 : VerifiedNonhalting4 := ⟨c2912M,
  GhostNGram.check_neverHalts c2912M c2912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2912t_closed)⟩
noncomputable def c2913M : Machine 4 := unpackMachine4 747972477
noncomputable def c2913tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13f33fcc03c43cc00c3c3030333cc
noncomputable def c2913tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cf0fe30ccc3ef3f7032f0c80fe
noncomputable def c2913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2913tl c2913tr
noncomputable def c2913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2913t⟩
theorem c2913tl_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tl.values = true := by
  decide +kernel
theorem c2913tr_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913tr.values = true := by
  decide +kernel
theorem c2913t_closed : every (GhostNGram.checkLocal c2913M c2913S 1) c2913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2913tl c2913tr (by decide +kernel) c2913tl_closed c2913tr_closed
noncomputable def c2913 : VerifiedNonhalting4 := ⟨c2913M,
  GhostNGram.check_neverHalts c2913M c2913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2913t_closed)⟩
noncomputable def c2914M : Machine 4 := unpackMachine4 757572477
noncomputable def c2914tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc3cf000c3c3033c03f0
noncomputable def c2914tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c73cc3333ccc0f30fcc
noncomputable def c2914tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c2914tll c2914tlr
noncomputable def c2914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc3fecff80fec0cb03ec3f8ffd0ff73fd33f73f13fc7ff1f3f7ffd
noncomputable def c2914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2914tl c2914tr
noncomputable def c2914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2914t⟩
theorem c2914tll_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tll.values = true := by
  decide +kernel
theorem c2914tlr_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tlr.values = true := by
  decide +kernel
theorem c2914tl_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c2914tll c2914tlr (by decide +kernel) c2914tll_closed c2914tlr_closed
theorem c2914tr_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914tr.values = true := by
  decide +kernel
theorem c2914t_closed : every (GhostNGram.checkLocal c2914M c2914S 1) c2914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2914tl c2914tr (by decide +kernel) c2914tl_closed c2914tr_closed
noncomputable def c2914 : VerifiedNonhalting4 := ⟨c2914M,
  GhostNGram.check_neverHalts c2914M c2914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2914t_closed)⟩
noncomputable def c2915M : Machine 4 := unpackMachine4 760772477
noncomputable def c2915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1cf30fccff30cccf330c0c00c3c30f0303cc
noncomputable def c2915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f8c33c0cb03e03fbff133f73f1f3c43f13fc7cfd
noncomputable def c2915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2915tl c2915tr
noncomputable def c2915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2915t⟩
theorem c2915tl_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tl.values = true := by
  decide +kernel
theorem c2915tr_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915tr.values = true := by
  decide +kernel
theorem c2915t_closed : every (GhostNGram.checkLocal c2915M c2915S 1) c2915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2915tl c2915tr (by decide +kernel) c2915tl_closed c2915tr_closed
noncomputable def c2915 : VerifiedNonhalting4 := ⟨c2915M,
  GhostNGram.check_neverHalts c2915M c2915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2915t_closed)⟩
noncomputable def c2916M : Machine 4 := unpackMachine4 767172477
noncomputable def c2916tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1cf30fccff30cccf330c0c00c3c30f0303cc
noncomputable def c2916tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcfff3f3cc3f3cfcf0fe30cf03ef3f703203f8cf3
noncomputable def c2916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2916tl c2916tr
noncomputable def c2916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2916t⟩
theorem c2916tl_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tl.values = true := by
  decide +kernel
theorem c2916tr_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916tr.values = true := by
  decide +kernel
theorem c2916t_closed : every (GhostNGram.checkLocal c2916M c2916S 1) c2916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2916tl c2916tr (by decide +kernel) c2916tl_closed c2916tr_closed
noncomputable def c2916 : VerifiedNonhalting4 := ⟨c2916M,
  GhostNGram.check_neverHalts c2916M c2916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2916t_closed)⟩
noncomputable def c2917M : Machine 4 := unpackMachine4 709580477
noncomputable def c2917tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c4fccff330f1f3300cc333000c00c3c3030303cc
noncomputable def c2917tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc330f3b3ce033800ec03b0ce00c8ffdfff43fd33f7cfdcff7032
noncomputable def c2917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2917tl c2917tr
noncomputable def c2917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2917t⟩
theorem c2917tl_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tl.values = true := by
  decide +kernel
theorem c2917tr_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917tr.values = true := by
  decide +kernel
theorem c2917t_closed : every (GhostNGram.checkLocal c2917M c2917S 1) c2917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2917tl c2917tr (by decide +kernel) c2917tl_closed c2917tr_closed
noncomputable def c2917 : VerifiedNonhalting4 := ⟨c2917M,
  GhostNGram.check_neverHalts c2917M c2917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2917t_closed)⟩
noncomputable def c2918M : Machine 4 := unpackMachine4 712780477
noncomputable def c2918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c403103c43f13f30cccf333c3000c0c303033fcc
noncomputable def c2918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf38c33c03bffdc0cb0cecff7cfd0ff70fd00f40fd33f4ffd
noncomputable def c2918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2918tl c2918tr
noncomputable def c2918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2918t⟩
theorem c2918tl_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tl.values = true := by
  decide +kernel
theorem c2918tr_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918tr.values = true := by
  decide +kernel
theorem c2918t_closed : every (GhostNGram.checkLocal c2918M c2918S 1) c2918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2918tl c2918tr (by decide +kernel) c2918tl_closed c2918tr_closed
noncomputable def c2918 : VerifiedNonhalting4 := ⟨c2918M,
  GhostNGram.check_neverHalts c2918M c2918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2918t_closed)⟩
noncomputable def c2919M : Machine 4 := unpackMachine4 715980477
noncomputable def c2919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc4cfdcfc70f10fc4ff1ff33ccc3f30c0c00c3c3033300f1
noncomputable def c2919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce30cf0cec0380ce0f38032c0c8ffd0ff73fdfff400e
noncomputable def c2919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2919tl c2919tr
noncomputable def c2919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2919t⟩
theorem c2919tl_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tl.values = true := by
  decide +kernel
theorem c2919tr_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919tr.values = true := by
  decide +kernel
theorem c2919t_closed : every (GhostNGram.checkLocal c2919M c2919S 1) c2919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2919tl c2919tr (by decide +kernel) c2919tl_closed c2919tr_closed
noncomputable def c2919 : VerifiedNonhalting4 := ⟨c2919M,
  GhostNGram.check_neverHalts c2919M c2919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2919t_closed)⟩
noncomputable def c2920M : Machine 4 := unpackMachine4 725580477
noncomputable def c2920tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b18c7d0000a3b3e930002becfa4c000b67ce930002b18fa4c000000006014748000180000a0001430002d98fa4c
noncomputable def c2920tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3e732810000000ca0400031f3281000167cca04002d9f67d0000a3b31f40002becc7d0016201d9f40058807ba64
noncomputable def c2920tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 764987344) c2920tll c2920tlr
noncomputable def c2920trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5a318c63e000a3de62a40028ecf9c501540000e08055007bc9d0001663e6540003ecf995000167ce654aa38003da5
noncomputable def c2920trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a8e000120c05a3ecfb4e2c68000edb805a59f663e01683b318f805a3ecc63e016801d98f805a0ecfb4e
noncomputable def c2920tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24253089342) c2920trl c2920trr
noncomputable def c2920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51968405) c2920tl c2920tr
noncomputable def c2920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x3dd9f600ed67cdf678ecfb31ec63df660eccb318c6300018000), (unpackWindows 5 3 5 0xb10154551c0028000), c2920t⟩
theorem c2920tll_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920tll.values = true := by
  decide +kernel
theorem c2920tlr_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920tlr.values = true := by
  decide +kernel
theorem c2920tl_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 764987344) c2920tll c2920tlr (by decide +kernel) c2920tll_closed c2920tlr_closed
theorem c2920trl_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920trl.values = true := by
  decide +kernel
theorem c2920trr_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920trr.values = true := by
  decide +kernel
theorem c2920tr_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24253089342) c2920trl c2920trr (by decide +kernel) c2920trl_closed c2920trr_closed
theorem c2920t_closed : every (GhostNGram.checkLocal c2920M c2920S 2) c2920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51968405) c2920tl c2920tr (by decide +kernel) c2920tl_closed c2920tr_closed
noncomputable def c2920 : VerifiedNonhalting4 := ⟨c2920M,
  GhostNGram.check_neverHalts c2920M c2920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2920t_closed)⟩
noncomputable def c2921M : Machine 4 := unpackMachine4 728780477
noncomputable def c2921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1fcc40f1f0c7fcc30c4f31f330c0c3333cf000c3c30ffc0fcc
noncomputable def c2921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf38c33c03bffdc0cb0cecff7cfd0ff7ff1cfc4ff133f4ffd
noncomputable def c2921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2921tl c2921tr
noncomputable def c2921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2921t⟩
theorem c2921tl_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tl.values = true := by
  decide +kernel
theorem c2921tr_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921tr.values = true := by
  decide +kernel
theorem c2921t_closed : every (GhostNGram.checkLocal c2921M c2921S 1) c2921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2921tl c2921tr (by decide +kernel) c2921tl_closed c2921tr_closed
noncomputable def c2921 : VerifiedNonhalting4 := ⟨c2921M,
  GhostNGram.check_neverHalts c2921M c2921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2921t_closed)⟩
noncomputable def c2922M : Machine 4 := unpackMachine4 731980477
noncomputable def c2922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f7ff133f73f1c3c43f13fc7fccf330fccf030030f0c0c0c33300f1
noncomputable def c2922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f0cfcf3cf3b00ec338c333cc8c32f0cbffdcff4ffdc0cbf32
noncomputable def c2922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2922tl c2922tr
noncomputable def c2922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2922t⟩
theorem c2922tl_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tl.values = true := by
  decide +kernel
theorem c2922tr_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922tr.values = true := by
  decide +kernel
theorem c2922t_closed : every (GhostNGram.checkLocal c2922M c2922S 1) c2922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2922tl c2922tr (by decide +kernel) c2922tl_closed c2922tr_closed
noncomputable def c2922 : VerifiedNonhalting4 := ⟨c2922M,
  GhostNGram.check_neverHalts c2922M c2922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2922t_closed)⟩
noncomputable def c2923M : Machine 4 := unpackMachine4 735180477
noncomputable def c2923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc4ff1c3c7fcc03c43f1f330c0c3333cf000c3c30ffc0fcc
noncomputable def c2923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccff3330cf0cecf3bc33c0c8ffdfff43fd33f7cfdcff700e
noncomputable def c2923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2923tl c2923tr
noncomputable def c2923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2923t⟩
theorem c2923tl_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923tl.values = true := by
  decide +kernel
theorem c2923tr_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923tr.values = true := by
  decide +kernel
theorem c2923t_closed : every (GhostNGram.checkLocal c2923M c2923S 1) c2923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2923tl c2923tr (by decide +kernel) c2923tl_closed c2923tr_closed
noncomputable def c2923 : VerifiedNonhalting4 := ⟨c2923M,
  GhostNGram.check_neverHalts c2923M c2923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2923t_closed)⟩
noncomputable def c2924M : Machine 4 := unpackMachine4 741580477
noncomputable def c2924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc70f1ff300f10fc4cccf333c3000c0c303030fcc
noncomputable def c2924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf03efff7032c3f83fdcff4cfd03f70fdf3f4ffd
noncomputable def c2924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2924tl c2924tr
noncomputable def c2924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2924t⟩
theorem c2924tl_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924tl.values = true := by
  decide +kernel
theorem c2924tr_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924tr.values = true := by
  decide +kernel
theorem c2924t_closed : every (GhostNGram.checkLocal c2924M c2924S 1) c2924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2924tl c2924tr (by decide +kernel) c2924tl_closed c2924tr_closed
noncomputable def c2924 : VerifiedNonhalting4 := ⟨c2924M,
  GhostNGram.check_neverHalts c2924M c2924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2924t_closed)⟩
noncomputable def c2925M : Machine 4 := unpackMachine4 744780477
noncomputable def c2925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1ff33ccc3f30c0c00c3c303330c31
noncomputable def c2925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf03efff7032c3f83fdcff4cfd03f70fdf3f4ffd
noncomputable def c2925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2925tl c2925tr
noncomputable def c2925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2925t⟩
theorem c2925tl_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tl.values = true := by
  decide +kernel
theorem c2925tr_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925tr.values = true := by
  decide +kernel
theorem c2925t_closed : every (GhostNGram.checkLocal c2925M c2925S 1) c2925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2925tl c2925tr (by decide +kernel) c2925tl_closed c2925tr_closed
noncomputable def c2925 : VerifiedNonhalting4 := ⟨c2925M,
  GhostNGram.check_neverHalts c2925M c2925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2925t_closed)⟩
noncomputable def c2926M : Machine 4 := unpackMachine4 747980477
noncomputable def c2926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff4cfdf3f4ff10fc73f1ffc40f13f33fcc3330030f0c0c0cf3330f1
noncomputable def c2926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfffe30cf3fe33fbcfe3ffbc3ec0f8c3e30c8ffdfff7032f0cb0fe
noncomputable def c2926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c2926tl c2926tr
noncomputable def c2926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2926t⟩
theorem c2926tl_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tl.values = true := by
  decide +kernel
theorem c2926tr_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926tr.values = true := by
  decide +kernel
theorem c2926t_closed : every (GhostNGram.checkLocal c2926M c2926S 1) c2926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c2926tl c2926tr (by decide +kernel) c2926tl_closed c2926tr_closed
noncomputable def c2926 : VerifiedNonhalting4 := ⟨c2926M,
  GhostNGram.check_neverHalts c2926M c2926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2926t_closed)⟩
noncomputable def c2927M : Machine 4 := unpackMachine4 757580477
noncomputable def c2927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3c43f1ff33ccc3f300f13030ff0ffc0cf000c3c30f3c0ccc
noncomputable def c2927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf03efff7032c3f83fdcff4cfd3fc7ff1f3f4ffd
noncomputable def c2927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2927tl c2927tr
noncomputable def c2927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2927t⟩
theorem c2927tl_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tl.values = true := by
  decide +kernel
theorem c2927tr_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927tr.values = true := by
  decide +kernel
theorem c2927t_closed : every (GhostNGram.checkLocal c2927M c2927S 1) c2927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2927tl c2927tr (by decide +kernel) c2927tl_closed c2927tr_closed
noncomputable def c2927 : VerifiedNonhalting4 := ⟨c2927M,
  GhostNGram.check_neverHalts c2927M c2927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2927t_closed)⟩
noncomputable def c2928M : Machine 4 := unpackMachine4 760780477
noncomputable def c2928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc70f1ff300f133c4cccf330c0c00c3c30f030fcc
noncomputable def c2928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fe30cf03efff7032c3f83fdcff4cfd3fc7ff1f3f4ffd
noncomputable def c2928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2928tl c2928tr
noncomputable def c2928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2928t⟩
theorem c2928tl_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928tl.values = true := by
  decide +kernel
theorem c2928tr_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928tr.values = true := by
  decide +kernel
theorem c2928t_closed : every (GhostNGram.checkLocal c2928M c2928S 1) c2928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2928tl c2928tr (by decide +kernel) c2928tl_closed c2928tr_closed
noncomputable def c2928 : VerifiedNonhalting4 := ⟨c2928M,
  GhostNGram.check_neverHalts c2928M c2928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2928t_closed)⟩
noncomputable def c2929M : Machine 4 := unpackMachine4 767180477
noncomputable def c2929tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f13f30cccf330c0c00c3c30f033fcc
noncomputable def c2929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcfff333cf3fe30cfcf3c0fbffdc0cb3fdf3f43fd3ff70fe
noncomputable def c2929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2929tl c2929tr
noncomputable def c2929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2929t⟩
theorem c2929tl_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tl.values = true := by
  decide +kernel
theorem c2929tr_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929tr.values = true := by
  decide +kernel
theorem c2929t_closed : every (GhostNGram.checkLocal c2929M c2929S 1) c2929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2929tl c2929tr (by decide +kernel) c2929tl_closed c2929tr_closed
noncomputable def c2929 : VerifiedNonhalting4 := ⟨c2929M,
  GhostNGram.check_neverHalts c2929M c2929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2929t_closed)⟩
noncomputable def c2930M : Machine 4 := unpackMachine4 709588477
noncomputable def c2930t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf38c33c0c800e0f380f1c3c4c0c00c3c300330cfd
noncomputable def c2930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2930t⟩
theorem c2930t_closed : every (GhostNGram.checkLocal c2930M c2930S 1) c2930t.values = true := by
  decide +kernel
noncomputable def c2930 : VerifiedNonhalting4 := ⟨c2930M,
  GhostNGram.check_neverHalts c2930M c2930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2930t_closed)⟩
noncomputable def c2931M : Machine 4 := unpackMachine4 715988477
noncomputable def c2931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce30cc0cec0c800e0f3b0f133f4c0c00c3c3003c4032
noncomputable def c2931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2931t⟩
theorem c2931t_closed : every (GhostNGram.checkLocal c2931M c2931S 1) c2931t.values = true := by
  decide +kernel
noncomputable def c2931 : VerifiedNonhalting4 := ⟨c2931M,
  GhostNGram.check_neverHalts c2931M c2931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2931t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
