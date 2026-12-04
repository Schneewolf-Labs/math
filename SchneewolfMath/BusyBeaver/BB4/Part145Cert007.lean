import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c354M : Machine 4 := unpackMachine4 7808788477
noncomputable def c354tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00cfc030c330f0cc0300c0c0c00330000c0c030f00c30330
noncomputable def c354tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3c430f1cc3c4f0f1000c400f1ccc30f30cfcc3300f1
noncomputable def c354tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13068) c354tll c354tlr
noncomputable def c354trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3000bfcf1003f700fd0f3c73cf1c33c4ccf1f33c4fcf1
noncomputable def c354trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc033f0003c003c00cfc0f08c3c23030bc0c200f0bc3c2
noncomputable def c354tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245762) c354trl c354trr
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c354t⟩
theorem c354tll_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tll.values = true := by
  decide +kernel
theorem c354tlr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tlr.values = true := by
  decide +kernel
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13068) c354tll c354tlr (by decide +kernel) c354tll_closed c354tlr_closed
theorem c354trl_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trl.values = true := by
  decide +kernel
theorem c354trr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354trr.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 2) c354tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245762) c354trl c354trr (by decide +kernel) c354trl_closed c354trr_closed
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 2) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 10368788477
noncomputable def c355tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00830203f70fd00080f1c3c4c0c00c0c3000c403d
noncomputable def c355tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf030f0c3003f3c23f0b0c23c080c20f08003
noncomputable def c355t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c355tl c355tr
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c355t⟩
theorem c355tl_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tl.values = true := by
  decide +kernel
theorem c355tr_closed : every (GhostNGram.checkLocal c355M c355S 1) c355tr.values = true := by
  decide +kernel
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c355tl c355tr (by decide +kernel) c355tl_closed c355tr_closed
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 11648788477
noncomputable def c356tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c40fdc3f403100c0c3030300f1
noncomputable def c356tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cf03033c303cf08fc2000f303
noncomputable def c356t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c356tl c356tr
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c356t⟩
theorem c356tl_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tl.values = true := by
  decide +kernel
theorem c356tr_closed : every (GhostNGram.checkLocal c356M c356S 1) c356tr.values = true := by
  decide +kernel
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c356tl c356tr (by decide +kernel) c356tl_closed c356tr_closed
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 14208788477
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff000c0ffcf0b0020f08fc203f40f1c3c4c0c00c0c3000c70fd
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 18048788477
noncomputable def c358tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f403100c0c303033031
noncomputable def c358tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff00cc3f03fffc20f0b3c23f08003
noncomputable def c358t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c358tl c358tr
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c358t⟩
theorem c358tl_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tl.values = true := by
  decide +kernel
theorem c358tr_closed : every (GhostNGram.checkLocal c358M c358S 1) c358tr.values = true := by
  decide +kernel
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c358tl c358tr (by decide +kernel) c358tl_closed c358tr_closed
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 23168788477
noncomputable def c359t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ff000c0ffcf0b0020f08fc203f40f1c3c4c0c00c0c3000c70fd
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c359t⟩
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  decide +kernel
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 24448788477
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c40fdc3f403100c0c3030300f1
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcfc303fc3c3cf08fc2000f3c3
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 1) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 128796477
noncomputable def c361t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c33f0c003c3f70020f0c0f1c3c4c0c00c0c3000c40fd
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c361t⟩
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  decide +kernel
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 384644477
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccf1f3c7002f0300f100c303030330f1
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 499868477
noncomputable def c363tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c0c3003c0cf0
noncomputable def c363tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c4fcc3030cccf333fcc
noncomputable def c363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c363tll c363tlr
noncomputable def c363trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdc3343cdcf37ff10fc73f13fc40cd
noncomputable def c363trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fecff80fec00803ec0fb0fe
noncomputable def c363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c363trl c363trr
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c363t⟩
theorem c363tll_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tll.values = true := by
  decide +kernel
theorem c363tlr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tlr.values = true := by
  decide +kernel
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c363tll c363tlr (by decide +kernel) c363tll_closed c363tlr_closed
theorem c363trl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363trl.values = true := by
  decide +kernel
theorem c363trr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363trr.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c363trl c363trr (by decide +kernel) c363trl_closed c363trr_closed
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 3008692477
noncomputable def c364tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33030cfccc333303ccc0300cf0cc3033030cc33030000c0303000cc03330
noncomputable def c364tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333c7ccf1033c400f1c03c70cf1300c7f30c000c7330cf0c30330c3cc33c031
noncomputable def c364tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c364tll c364tlr
noncomputable def c364trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf334fccdf33370ccd333343ccdf033700cd30337fcf1cf3c4fcf1003340ccd
noncomputable def c364trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f030f0003fccc2c000f000fc330bc0c20330b00c23000800c230308ccc2
noncomputable def c364tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261325) c364trl c364trr
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c364t⟩
theorem c364tll_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tll.values = true := by
  decide +kernel
theorem c364tlr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tlr.values = true := by
  decide +kernel
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c364tll c364tlr (by decide +kernel) c364tll_closed c364tlr_closed
theorem c364trl_closed : every (GhostNGram.checkLocal c364M c364S 2) c364trl.values = true := by
  decide +kernel
theorem c364trr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364trr.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 2) c364tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261325) c364trl c364trr (by decide +kernel) c364trl_closed c364trr_closed
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 2) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 4288692477
noncomputable def c365tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc30c00c33030cfccc333303ccc0300cf0cc3033030cc33030000c0303000cc03330
noncomputable def c365tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf1333c7ccf1033c400f1c03c70cf1300c40031c00c4f30c0cc33330cfcc33c031
noncomputable def c365tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246540) c365tll c365tlr
noncomputable def c365trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x23f337fccd0f334cccdf33373ccd03334c0cdf033400cd3f3c7fcf1c03370ccd
noncomputable def c365trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f030f0003c0003c000f000f333080cc2c3308c0c20030b00c2f030bccc2
noncomputable def c365tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c365trl c365trr
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c365t⟩
theorem c365tll_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tll.values = true := by
  decide +kernel
theorem c365tlr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tlr.values = true := by
  decide +kernel
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246540) c365tll c365tlr (by decide +kernel) c365tll_closed c365tlr_closed
theorem c365trl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trl.values = true := by
  decide +kernel
theorem c365trr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365trr.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c365trl c365trr (by decide +kernel) c365trl_closed c365trr_closed
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 5568692477
noncomputable def c366tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf030cf03fc0c0cccc0f3000c0c300cc3f30
noncomputable def c366tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c733103c70f100c7031cc30f0cfc30331
noncomputable def c366tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c366tll c366tlr
noncomputable def c366trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30b002cc080c2f3343cd03370cd33373cd
noncomputable def c366trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c0c3cf080030c0c3c3
noncomputable def c366tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c366trl c366trr
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c366t⟩
theorem c366tll_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tll.values = true := by
  decide +kernel
theorem c366tlr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tlr.values = true := by
  decide +kernel
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c366tll c366tlr (by decide +kernel) c366tll_closed c366tlr_closed
theorem c366trl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366trl.values = true := by
  decide +kernel
theorem c366trr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366trr.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c366trl c366trr (by decide +kernel) c366trl_closed c366trr_closed
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 8128692477
noncomputable def c367tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3033f3033c0ff00cc333000c303030c0f30
noncomputable def c367tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4331ccc40f1fc300310c3330c3c33031
noncomputable def c367tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c367tll c367tlr
noncomputable def c367trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b3cdc00b3023337ccdf3c40cdc3343cd
noncomputable def c367trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf0c0c0c30f0b3c2000c3c3
noncomputable def c367tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c367trl c367trr
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c367t⟩
theorem c367tll_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tll.values = true := by
  decide +kernel
theorem c367tlr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tlr.values = true := by
  decide +kernel
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c367tll c367tlr (by decide +kernel) c367tll_closed c367tlr_closed
theorem c367trl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367trl.values = true := by
  decide +kernel
theorem c367trr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367trr.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c367trl c367trr (by decide +kernel) c367trl_closed c367trr_closed
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 9408692477
noncomputable def c368tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf030cf03fc0c0cccc0f3000c0c300cc3f30
noncomputable def c368tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c733103c70f100c7031cc30f0cfc30331
noncomputable def c368tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c368tll c368tlr
noncomputable def c368trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30b002cc080c2f3343cd03370cd33373cd
noncomputable def c368trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf003c30f033c0c3cf080030c0c3c3
noncomputable def c368tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c368trl c368trr
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c368t⟩
theorem c368tll_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tll.values = true := by
  decide +kernel
theorem c368tlr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tlr.values = true := by
  decide +kernel
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c368tll c368tlr (by decide +kernel) c368tll_closed c368tlr_closed
theorem c368trl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trl.values = true := by
  decide +kernel
theorem c368trr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368trr.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c368trl c368trr (by decide +kernel) c368trl_closed c368trr_closed
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 10688692477
noncomputable def c369tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c0c30cf03fc0c0cccc0f3000c0c300cc3f30
noncomputable def c369tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf1c0c43313c33f0c00c7331
noncomputable def c369tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c369tll c369tlr
noncomputable def c369trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30b0020c0b3020f373cdc334ccdf334002
noncomputable def c369trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c00f0c3c0cf0c0c0c30f0b3c2000c3c3
noncomputable def c369tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c369trl c369trr
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369tll_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tll.values = true := by
  decide +kernel
theorem c369tlr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tlr.values = true := by
  decide +kernel
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c369tll c369tlr (by decide +kernel) c369tll_closed c369tlr_closed
theorem c369trl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369trl.values = true := by
  decide +kernel
theorem c369trr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369trr.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c369trl c369trr (by decide +kernel) c369trl_closed c369trr_closed
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 11968692477
noncomputable def c370tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0cf033f3033c0ff00cc333000c0c30f0c0f30
noncomputable def c370tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7c310cc733100c7031cc30f0cfc30c31
noncomputable def c370tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c370tll c370tlr
noncomputable def c370trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c30b3cdc00b3023337ccdf3c40cdc3343cd
noncomputable def c370trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf0f3c3c3003c30f0c0f303cf08003c00c0c3
noncomputable def c370tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c370trl c370trr
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c370t⟩
theorem c370tll_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tll.values = true := by
  decide +kernel
theorem c370tlr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tlr.values = true := by
  decide +kernel
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c370tll c370tlr (by decide +kernel) c370tll_closed c370tlr_closed
theorem c370trl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370trl.values = true := by
  decide +kernel
theorem c370trr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370trr.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c370trl c370trr (by decide +kernel) c370trl_closed c370trr_closed
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 14528692477
noncomputable def c371tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x231549fecd80155dafb36005549fecd8559a0ec9ea1566801dac82c5527fb360aad8000ea06ab60003a80002800050c0000000060000049f2180000b27c943000283b27a8
noncomputable def c371tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1d93e4540550008d99559a00015d000000032810000f90ca04058f6be5642c63daf9590b18c9fe5648c55dafb360058c9fe5648c6327f9592318f6be564
noncomputable def c371tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 761675902168) c371tll c371tlr
noncomputable def c371trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22ab03b5f35015400765b62ab764ff358c635f662a4aab764ff352aac0ed7cd4002d7d98a901635f662a4b18bfd98a9000aff662a4058bfd98a98c62ff662a4b18d7d98a9
noncomputable def c371trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8aac0ec9afe2ab001d6d72a8c000100daa300004032aac0ec9afe315764fb7a2c540ed6de8055764fb4a01540000c0acd500003022c55d93edea31503b5b7a
noncomputable def c371tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3080833849709) c371trl c371trr
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3080833764761) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xed7d27f800e83b5076527cbb278000), (unpackWindows 12 3 5 0x8aac555a31896310162ab36315162ab35402a80028000), c371t⟩
theorem c371tll_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tll.values = true := by
  decide +kernel
theorem c371tlr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tlr.values = true := by
  decide +kernel
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 761675902168) c371tll c371tlr (by decide +kernel) c371tll_closed c371tlr_closed
theorem c371trl_closed : every (GhostNGram.checkLocal c371M c371S 2) c371trl.values = true := by
  decide +kernel
theorem c371trr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371trr.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 2) c371tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3080833849709) c371trl c371trr (by decide +kernel) c371trl_closed c371trr_closed
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 2) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3080833764761) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 15808692477
noncomputable def c372tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3030c3c030030cfccc333303ccc0300cf0cc3033030cc0f030000c3303000cc03330
noncomputable def c372tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf1c33c4ccf10c3c400f1c03c40cf1f00c7f30c300c7330cf0c30330c3cc303031
noncomputable def c372tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49932) c372tll c372tlr
noncomputable def c372trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fccdcf334fccdf33370ccd333343ccdcc337c0cd0c337fcf1cf3c4fcf1303340ccd
noncomputable def c372trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff033f000ffccc2c000f003fc330bc0c20330b00c2f000800c230308ccc2
noncomputable def c372tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c372trl c372trr
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c372t⟩
theorem c372tll_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tll.values = true := by
  decide +kernel
theorem c372tlr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tlr.values = true := by
  decide +kernel
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49932) c372tll c372tlr (by decide +kernel) c372tll_closed c372tlr_closed
theorem c372trl_closed : every (GhostNGram.checkLocal c372M c372S 2) c372trl.values = true := by
  decide +kernel
theorem c372trr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372trr.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 2) c372tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c372trl c372trr (by decide +kernel) c372trl_closed c372trr_closed
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 2) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 17088692477
noncomputable def c373tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc0c330f0cc00330000c330303c0c30330
noncomputable def c373tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30c30cf0c30030c3ccc3f3300c033030c
noncomputable def c373tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209712) c373tlll c373tllr
noncomputable def c373tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c73cf13f3c7ccf1c33c4ccf10f3c700f1cc0c400f1f00c4f30cfcc30c0310c0c40cf1
noncomputable def c373tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c373tll c373tlr
noncomputable def c373trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf334cccdf33340ccdf033430cdcc3370ccd
noncomputable def c373trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3030800c2c030830023f337fccd3000b3002
noncomputable def c373trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212173) c373trll c373trlr
noncomputable def c373trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cfc033fc0cff003f3000c003f300ff3cc2f33083cc2c330830c2cc3080cc23330b0003
noncomputable def c373tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245954) c373trl c373trr
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c373t⟩
theorem c373tlll_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tlll.values = true := by
  decide +kernel
theorem c373tllr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tllr.values = true := by
  decide +kernel
theorem c373tll_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209712) c373tlll c373tllr (by decide +kernel) c373tlll_closed c373tllr_closed
theorem c373tlr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tlr.values = true := by
  decide +kernel
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c373tll c373tlr (by decide +kernel) c373tll_closed c373tlr_closed
theorem c373trll_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trll.values = true := by
  decide +kernel
theorem c373trlr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trlr.values = true := by
  decide +kernel
theorem c373trl_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212173) c373trll c373trlr (by decide +kernel) c373trll_closed c373trlr_closed
theorem c373trr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373trr.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 2) c373tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245954) c373trl c373trr (by decide +kernel) c373trl_closed c373trr_closed
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 2) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 18368692477
noncomputable def c374tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf0ccc0f30fcc3c3000c303030c0330
noncomputable def c374tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3330c3c33c0c003300c303030c
noncomputable def c374tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4080) c374tlll c374tllr
noncomputable def c374tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x34cf1f3c40f1c0c4331ccc70f1
noncomputable def c374tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc337f0d033730d3037c0d0c34f0d
noncomputable def c374tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c374tlrl c374tlrr
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c374tll c374tlr
noncomputable def c374trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x308302cc08002f3343cdcf37002
noncomputable def c374trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3033c0cc030f0b3c2000fc03
noncomputable def c374trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c374trll c374trlr
noncomputable def c374trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcfc3330fcc30f0ffc3
noncomputable def c374trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c374trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 831) c374trrl c374trrr
noncomputable def c374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c374trl c374trr
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c374t⟩
theorem c374tlll_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tlll.values = true := by
  decide +kernel
theorem c374tllr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tllr.values = true := by
  decide +kernel
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4080) c374tlll c374tllr (by decide +kernel) c374tlll_closed c374tllr_closed
theorem c374tlrl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tlrl.values = true := by
  decide +kernel
theorem c374tlrr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tlrr.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c374tlrl c374tlrr (by decide +kernel) c374tlrl_closed c374tlrr_closed
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374trll_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trll.values = true := by
  decide +kernel
theorem c374trlr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trlr.values = true := by
  decide +kernel
theorem c374trl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c374trll c374trlr (by decide +kernel) c374trll_closed c374trlr_closed
theorem c374trrl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trrl.values = true := by
  decide +kernel
theorem c374trrr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trrr.values = true := by
  decide +kernel
theorem c374trr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 831) c374trrl c374trrr (by decide +kernel) c374trrl_closed c374trrr_closed
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c374trl c374trr (by decide +kernel) c374trl_closed c374trr_closed
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 22208692477
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031003c7300c0cc33330c0ccc33330000c3303000cc0300c
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003fc0cfcc0c23330b000303334cccd033c4ccf130334c002
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 2) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 2) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 23488692477
noncomputable def c376tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf030cf03fc0c0cccc0f3000c0c300cc3f30
noncomputable def c376tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c733103c70f100c7031cc30f0cfc30331
noncomputable def c376tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c376tll c376tlr
noncomputable def c376trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30b002cc080c2f3343cd03370cd33373cd
noncomputable def c376trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff00fc33f03fc0c3cf080030c0c3c3
noncomputable def c376tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c376trl c376trr
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c376t⟩
theorem c376tll_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tll.values = true := by
  decide +kernel
theorem c376tlr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tlr.values = true := by
  decide +kernel
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c376tll c376tlr (by decide +kernel) c376tll_closed c376tlr_closed
theorem c376trl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376trl.values = true := by
  decide +kernel
theorem c376trr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376trr.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c376trl c376trr (by decide +kernel) c376trl_closed c376trr_closed
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 24768692477
noncomputable def c377tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3033c0cf3c0ff0ffc0f30fcc033000c0c30ccc0cf0
noncomputable def c377tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4cf13cc7f3103c70310cc7f0ccc30f0c00c7331
noncomputable def c377tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c377tll c377tlr
noncomputable def c377trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30b0c2ff37002cc083cdcf34ccd03370cdf334fcd
noncomputable def c377trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0fff3c300fc33f030f0c3cf080030c0c3c3
noncomputable def c377tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c377trl c377trr
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c377t⟩
theorem c377tll_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tll.values = true := by
  decide +kernel
theorem c377tlr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tlr.values = true := by
  decide +kernel
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c377tll c377tlr (by decide +kernel) c377tll_closed c377tlr_closed
theorem c377trl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trl.values = true := by
  decide +kernel
theorem c377trr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377trr.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c377trl c377trr (by decide +kernel) c377trl_closed c377trr_closed
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 451908477
noncomputable def c378tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c0330ff0ffc000c33c3cf000c0c3003c03f0
noncomputable def c378tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc4f3103c70f1c0c43310f30fcc00c7331
noncomputable def c378tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c378tll c378tlr
noncomputable def c378trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xec038302cc08f023f34002c3343cdcf37002
noncomputable def c378trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0c0c3c30c3c30f3b3cecc380cec338003
noncomputable def c378tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c378trl c378trr
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c378t⟩
theorem c378tll_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tll.values = true := by
  decide +kernel
theorem c378tlr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tlr.values = true := by
  decide +kernel
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c378tll c378tlr (by decide +kernel) c378tll_closed c378tlr_closed
theorem c378trl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378trl.values = true := by
  decide +kernel
theorem c378trr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378trr.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c378trl c378trr (by decide +kernel) c378trl_closed c378trr_closed
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 455108477
noncomputable def c379tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccffc0c0c3333cf000c0c3033c0ff0
noncomputable def c379tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c43f10034f31c0c4331ccc40f1
noncomputable def c379tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c379tll c379tlr
noncomputable def c379trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300e0c0b3023c080020f373cd3f37002
noncomputable def c379trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf0f0c30f0c003cc3b0cecf380c3
noncomputable def c379tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c379trl c379trr
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c379t⟩
theorem c379tll_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tll.values = true := by
  decide +kernel
theorem c379tlr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tlr.values = true := by
  decide +kernel
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c379tll c379tlr (by decide +kernel) c379tll_closed c379tlr_closed
theorem c379trl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379trl.values = true := by
  decide +kernel
theorem c379trr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379trr.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c379trl c379trr (by decide +kernel) c379trl_closed c379trr_closed
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 467908477
noncomputable def c380tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f03c3c0fcf0ccfc33c30000c33030030c33f30
noncomputable def c380tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10ccc4cf310fcc4c0313ffc0300c0f030cc31
noncomputable def c380tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c380tll c380tlr
noncomputable def c380trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0233008330233c083fcd3333433cd33f34c002
noncomputable def c380trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfc3c0f0cc3c3c3f0cc0c3c000f0c03c3c0cccc3
noncomputable def c380tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c380trl c380trr
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c380t⟩
theorem c380tll_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tll.values = true := by
  decide +kernel
theorem c380tlr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tlr.values = true := by
  decide +kernel
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c380tll c380tlr (by decide +kernel) c380tll_closed c380tlr_closed
theorem c380trl_closed : every (GhostNGram.checkLocal c380M c380S 2) c380trl.values = true := by
  decide +kernel
theorem c380trr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380trr.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 2) c380tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c380trl c380trr (by decide +kernel) c380trl_closed c380trr_closed
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 2) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 477508477
noncomputable def c381tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc03ff00cfc03cf03f3c333f00c3c33c30cfcc33030000c030300f0c0f0f0
noncomputable def c381tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf100334cf310ccc40f310fcc4c031330c43c0c3ffc0300c000c40331
noncomputable def c381tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c381tll c381tlr
noncomputable def c381trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc080f0e03c0803020cc08cf0230008cfcd0ff3433cd3333403cd03f34cc02
noncomputable def c381trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fc333f0cc3c300f0f03c303f0cc0c30330f0f030300f0c030030cccc3
noncomputable def c381tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c381trl c381trr
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c381t⟩
theorem c381tll_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tll.values = true := by
  decide +kernel
theorem c381tlr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tlr.values = true := by
  decide +kernel
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c381tll c381tlr (by decide +kernel) c381tll_closed c381tlr_closed
theorem c381trl_closed : every (GhostNGram.checkLocal c381M c381S 2) c381trl.values = true := by
  decide +kernel
theorem c381trr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381trr.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 2) c381tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c381trl c381trr (by decide +kernel) c381trl_closed c381trr_closed
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 2) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 487108477
noncomputable def c382tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff300313033c0cf333cf03fc3c3000c0c3033c3ff0
noncomputable def c382tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffc4c0d33c7cf13fc7f3103c733130c43313cc70f1
noncomputable def c382tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c382tll c382tlr
noncomputable def c382trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c0bf02c008302cc0b3cd3f37ccdc334ccd0f37fcd
noncomputable def c382trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f3c3000c0c3c30ff3ec3fb33ec0f833e3cfb3fe
noncomputable def c382tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c382trl c382trr
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c382t⟩
theorem c382tll_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tll.values = true := by
  decide +kernel
theorem c382tlr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tlr.values = true := by
  decide +kernel
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c382tll c382tlr (by decide +kernel) c382tll_closed c382tlr_closed
theorem c382trl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trl.values = true := by
  decide +kernel
theorem c382trr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382trr.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c382trl c382trr (by decide +kernel) c382trl_closed c382trr_closed
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 499908477
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c4333103cc43ccc0c03030cc300c433f00f3c0fcf03c3c00030cc0c030f0033c03ff0
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc33330c03c3c000c0f3e33cf8c0c303c08c0020cc0833cd3033403cd03f34c03e
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 2) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 2) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 509508477
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc400f100cc4300c300c433310cfc03cf03f3c030f0000c330303c3c03ff0
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c303f0c0cc3c000cc0c33330c330203c080fcd00f3433cd300080f3e
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 2) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 2) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 448716477
noncomputable def c385tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0cf3c333300fcc33f300f0c33c30000c03030cc0c03330
noncomputable def c385tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4cc3130cc4cf31000c4c031cffc0300c0f0300c31
noncomputable def c385tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c385tll c385tlr
noncomputable def c385trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf020000cc00233008c30233334c3cd00334c0cd03334cfcd
noncomputable def c385trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f0f00c3c330f03c30cc0f0f03c300c0303c0c0c3f03
noncomputable def c385tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196611) c385trl c385trr
noncomputable def c385t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c385tl c385tr
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c385t⟩
theorem c385tll_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tll.values = true := by
  decide +kernel
theorem c385tlr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tlr.values = true := by
  decide +kernel
theorem c385tl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c385tll c385tlr (by decide +kernel) c385tll_closed c385tlr_closed
theorem c385trl_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trl.values = true := by
  decide +kernel
theorem c385trr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385trr.values = true := by
  decide +kernel
theorem c385tr_closed : every (GhostNGram.checkLocal c385M c385S 2) c385tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196611) c385trl c385trr (by decide +kernel) c385trl_closed c385trr_closed
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 2) c385t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c385tl c385tr (by decide +kernel) c385tl_closed c385tr_closed
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 499948477
noncomputable def c386tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff030303f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c386tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7fcc00c70310f333ccc330cccf330fcc
noncomputable def c386tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c386tll c386tlr
noncomputable def c386trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300200fb3fd3ff7ffd03f70fdcfc4ff1ffc43fd
noncomputable def c386trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fe3ffbffe33fbcfe30f80fec3f83fe
noncomputable def c386tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c386trl c386trr
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c386t⟩
theorem c386tll_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tll.values = true := by
  decide +kernel
theorem c386tlr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tlr.values = true := by
  decide +kernel
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c386tll c386tlr (by decide +kernel) c386tll_closed c386tlr_closed
theorem c386trl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386trl.values = true := by
  decide +kernel
theorem c386trr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386trr.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c386trl c386trr (by decide +kernel) c386trl_closed c386trr_closed
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 451972477
noncomputable def c387tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffc000c30333f000c0c300fc0ff0
noncomputable def c387tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4fccf3303cccf33fcc
noncomputable def c387tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c387tll c387tlr
noncomputable def c387trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff40fdcfc4ff1ffc70fd
noncomputable def c387trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cecf380cec00800ec03b0ce
noncomputable def c387tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c387trl c387trr
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c387t⟩
theorem c387tll_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tll.values = true := by
  decide +kernel
theorem c387tlr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tlr.values = true := by
  decide +kernel
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c387tll c387tlr (by decide +kernel) c387tll_closed c387tlr_closed
theorem c387trl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387trl.values = true := by
  decide +kernel
theorem c387trr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387trr.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c387trl c387trr (by decide +kernel) c387trl_closed c387trr_closed
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 455172477
noncomputable def c388tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc30f000c0c3003c03f0
noncomputable def c388tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c4fccf3303cccf33fcc
noncomputable def c388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c388tll c388tlr
noncomputable def c388trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff7ff10fc73f13fc403d
noncomputable def c388trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cecf380cefff7002c03b0ce
noncomputable def c388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c388trl c388trr
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c388t⟩
theorem c388tll_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tll.values = true := by
  decide +kernel
theorem c388tlr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tlr.values = true := by
  decide +kernel
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c388tll c388tlr (by decide +kernel) c388tll_closed c388tlr_closed
theorem c388trl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388trl.values = true := by
  decide +kernel
theorem c388trr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388trr.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c388trl c388trr (by decide +kernel) c388trl_closed c388trr_closed
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 458372477
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccffc0c0c33333f000c0c300fc0ff0
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c4031cf30fccff33031
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff70fd3fc7ff103f43fd
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cecf380cec00800ec03b0ce
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 467972477
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcc300c40ff00c03033cc0fcc003f0000c330300ccc033f0
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc000cccce30f38cfce03ff4c00203fc4c0fd033f4c0ce
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 2) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 2) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 471172477
noncomputable def c391tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c33333f03fc3ff033c3cf000c0c30f0c03f0
noncomputable def c391tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc4c31f0c4331ff300310f333cc3f33031
noncomputable def c391tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c391tll c391tlr
noncomputable def c391trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ff103f70fd0fc73f1fcc40f1c3c4ff1
noncomputable def c391trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ce0f3b3cec00b00ecff4ffdfff40ce
noncomputable def c391tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c391trl c391trr
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c391t⟩
theorem c391tll_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tll.values = true := by
  decide +kernel
theorem c391tlr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tlr.values = true := by
  decide +kernel
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c391tll c391tlr (by decide +kernel) c391tll_closed c391tlr_closed
theorem c391trl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391trl.values = true := by
  decide +kernel
theorem c391trr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391trr.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c391trl c391trr (by decide +kernel) c391trl_closed c391trr_closed
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 474372477
noncomputable def c392tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf333cc3333ff03033ccccfc3cf00fc3c3000c0c3033c0ff0
noncomputable def c392tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f1cfc40f13cc7f31c3c7c310cc7031ff3003130c7331
noncomputable def c392tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c392tll c392tlr
noncomputable def c392trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c020c0b0023ff7ffd300bcfd0ff70fdffc40fd33f73fd
noncomputable def c392trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3cf0c0c3000f003c30f0ce0f3b00e3c0bf02033b3ce
noncomputable def c392tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c392trl c392trr
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c392t⟩
theorem c392tll_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tll.values = true := by
  decide +kernel
theorem c392tlr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tlr.values = true := by
  decide +kernel
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c392tll c392tlr (by decide +kernel) c392tll_closed c392tlr_closed
theorem c392trl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trl.values = true := by
  decide +kernel
theorem c392trr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392trr.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c392trl c392trr (by decide +kernel) c392trl_closed c392trr_closed
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 477572477
noncomputable def c393tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc0300c03fc033f0ccfc03ff0cc3c33f30003c33c30000c33030cccc33cf0
noncomputable def c393tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3d030f403f133cc400f103fc4c031330c433cc0c3303ccc0ff30c331
noncomputable def c393tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c393tll c393tlr
noncomputable def c393trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30338ccce30c38c00e33038cf0e30c08c002330080ffd333f4c3fd33ff4cf02
noncomputable def c393trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c3c3f0f00c3c3c0c3f03c330c3c03c0c0c300333f3b0003c300c3303
noncomputable def c393tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c393trl c393trr
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c393t⟩
theorem c393tll_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tll.values = true := by
  decide +kernel
theorem c393tlr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tlr.values = true := by
  decide +kernel
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c393tll c393tlr (by decide +kernel) c393tll_closed c393tlr_closed
theorem c393trl_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trl.values = true := by
  decide +kernel
theorem c393trr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393trr.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 2) c393tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c393trl c393trr (by decide +kernel) c393trl_closed c393trr_closed
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 2) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 483972477
noncomputable def c394tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3333ff030333f000c0c300fc0ff0
noncomputable def c394tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c7fcc0f333cc3f30031
noncomputable def c394tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c394tll c394tlr
noncomputable def c394tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fecff80fec00b03ec3f8ffd0ff73fd03f73f13fc7ff1c3f7ffd
noncomputable def c394t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c394tl c394tr
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c394t⟩
theorem c394tll_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tll.values = true := by
  decide +kernel
theorem c394tlr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tlr.values = true := by
  decide +kernel
theorem c394tl_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c394tll c394tlr (by decide +kernel) c394tll_closed c394tlr_closed
theorem c394tr_closed : every (GhostNGram.checkLocal c394M c394S 1) c394tr.values = true := by
  decide +kernel
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c394tl c394tr (by decide +kernel) c394tl_closed c394tr_closed
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 487172477
noncomputable def c395tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc333ff030300cc0fc33f000c0c30f0c0ff0
noncomputable def c395tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c703130c40f13f33fccf3303cccf30031
noncomputable def c395tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c395tll c395tlr
noncomputable def c395trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff4cfdf3f43fd30f40fdcfc4ff1ffc70fd
noncomputable def c395trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f83fecffb03efff700200f80fe
noncomputable def c395tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c395trl c395trr
noncomputable def c395t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c395tl c395tr
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c395t⟩
theorem c395tll_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tll.values = true := by
  decide +kernel
theorem c395tlr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tlr.values = true := by
  decide +kernel
theorem c395tl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c395tll c395tlr (by decide +kernel) c395tll_closed c395tlr_closed
theorem c395trl_closed : every (GhostNGram.checkLocal c395M c395S 1) c395trl.values = true := by
  decide +kernel
theorem c395trr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395trr.values = true := by
  decide +kernel
theorem c395tr_closed : every (GhostNGram.checkLocal c395M c395S 1) c395tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c395trl c395trr (by decide +kernel) c395trl_closed c395trr_closed
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c395tl c395tr (by decide +kernel) c395tl_closed c395tr_closed
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 490372477
noncomputable def c396tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf333cc3030cccf3333f03fc3c3000c0c300fc3ff0
noncomputable def c396tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f130c7c31ff30031c0c40f1
noncomputable def c396tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c396tll c396tlr
noncomputable def c396trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c02c0fbffdc008c020ff73fdc3f4cfdf3f4ffd
noncomputable def c396trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00f3fe3ffbffe33fbcfef0f80fec3f83fe
noncomputable def c396tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c396trl c396trr
noncomputable def c396t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c396tl c396tr
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c396t⟩
theorem c396tll_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tll.values = true := by
  decide +kernel
theorem c396tlr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tlr.values = true := by
  decide +kernel
theorem c396tl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c396tll c396tlr (by decide +kernel) c396tll_closed c396tlr_closed
theorem c396trl_closed : every (GhostNGram.checkLocal c396M c396S 1) c396trl.values = true := by
  decide +kernel
theorem c396trr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396trr.values = true := by
  decide +kernel
theorem c396tr_closed : every (GhostNGram.checkLocal c396M c396S 1) c396tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c396trl c396trr (by decide +kernel) c396trl_closed c396trr_closed
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c396tl c396tr (by decide +kernel) c396tl_closed c396tr_closed
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 499972477
noncomputable def c397tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c397tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c4fccf3303cccf33fcc
noncomputable def c397tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c397tll c397tlr
noncomputable def c397trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff7ff10fc73f13fc40fd
noncomputable def c397trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fecff80fefff7002c0fb0fe
noncomputable def c397tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c397trl c397trr
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c397t⟩
theorem c397tll_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tll.values = true := by
  decide +kernel
theorem c397tlr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tlr.values = true := by
  decide +kernel
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c397tll c397tlr (by decide +kernel) c397tll_closed c397tlr_closed
theorem c397trl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397trl.values = true := by
  decide +kernel
theorem c397trr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397trr.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c397trl c397trr (by decide +kernel) c397trl_closed c397trr_closed
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 503172477
noncomputable def c398tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcccffc0c0cf0333f000c0c300fc0ff0
noncomputable def c398tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c7fcc0f333cc3f30031
noncomputable def c398tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c398tll c398tlr
noncomputable def c398trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff4ff1f3c43f1cfc7ff1
noncomputable def c398trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fecff80fefff7002c0fb0fe
noncomputable def c398tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c398trl c398trr
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c398t⟩
theorem c398tll_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tll.values = true := by
  decide +kernel
theorem c398tlr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tlr.values = true := by
  decide +kernel
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c398tll c398tlr (by decide +kernel) c398tll_closed c398tlr_closed
theorem c398trl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398trl.values = true := by
  decide +kernel
theorem c398trr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398trr.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c398trl c398trr (by decide +kernel) c398trl_closed c398trr_closed
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 509572477
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33d00fc40ff1300c433cc0ff3000f10c3300ff00c0300cf0000c330300cfc03ccc
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc30f30c33c3c000cc3fe33ff830c3303f8c33e33cf8c002303f40ffd300f8ccfe
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 2) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 2) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 451980477
noncomputable def c400tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c400tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0380fdcfc4ff1ffc70fd
noncomputable def c400t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c400tl c400tr
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c400t⟩
theorem c400tl_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tl.values = true := by
  decide +kernel
theorem c400tr_closed : every (GhostNGram.checkLocal c400M c400S 1) c400tr.values = true := by
  decide +kernel
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c400tl c400tr (by decide +kernel) c400tl_closed c400tr_closed
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 455180477
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0380fdcfc4ff1ffc70fd
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 458380477
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3000b002c0380fdcfc4ff1ffc70fd
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 461580477
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0380fdcfc4ff1ffc70fd
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 467980477
noncomputable def c404tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf00c030f3300ccc33330cc3c03c30cf0c33030000c030303c0c0fc30
noncomputable def c404tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f103fc400f1330c4c33100fc433cc3cf303ccc0c330f0cc3f330c031
noncomputable def c404tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c404tll c404tlr
noncomputable def c404trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00ef0038cc0230ff4c00230c08ccfd0f3f430fd003f4c0fd033f403fd
noncomputable def c404trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc030f0cc3c000f0c03c0c0fc0ce3333bc30ef3038c30e3033bccce
noncomputable def c404tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c404trl c404trr
noncomputable def c404t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c404tl c404tr
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c404t⟩
theorem c404tll_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tll.values = true := by
  decide +kernel
theorem c404tlr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tlr.values = true := by
  decide +kernel
theorem c404tl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c404tll c404tlr (by decide +kernel) c404tll_closed c404tlr_closed
theorem c404trl_closed : every (GhostNGram.checkLocal c404M c404S 2) c404trl.values = true := by
  decide +kernel
theorem c404trr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404trr.values = true := by
  decide +kernel
theorem c404tr_closed : every (GhostNGram.checkLocal c404M c404S 2) c404tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c404trl c404trr (by decide +kernel) c404trl_closed c404trr_closed
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 2) c404t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c404tl c404tr (by decide +kernel) c404tl_closed c404tr_closed
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 471180477
noncomputable def c405tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf330c0c3333cf000c0c30f0c3ff0
noncomputable def c405tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4f31fcc4c31ff30031c0c7c31
noncomputable def c405tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c405tll c405tlr
noncomputable def c405trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70fd33f7ff10fc73f13fc40fd
noncomputable def c405trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cecf3b002cff4ffdfff700e
noncomputable def c405tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c405trl c405trr
noncomputable def c405t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c405tl c405tr
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c405t⟩
theorem c405tll_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tll.values = true := by
  decide +kernel
theorem c405tlr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tlr.values = true := by
  decide +kernel
theorem c405tl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c405tll c405tlr (by decide +kernel) c405tll_closed c405tlr_closed
theorem c405trl_closed : every (GhostNGram.checkLocal c405M c405S 1) c405trl.values = true := by
  decide +kernel
theorem c405trr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405trr.values = true := by
  decide +kernel
theorem c405tr_closed : every (GhostNGram.checkLocal c405M c405S 1) c405tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c405trl c405trr (by decide +kernel) c405trl_closed c405trr_closed
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c405tl c405tr (by decide +kernel) c405tl_closed c405tr_closed
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 474380477
noncomputable def c406tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff30cccf330fccf3c3ff000c0c30f0c0c0c
noncomputable def c406tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f13cc7f31c0c4c31f0c40f1
noncomputable def c406tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c406tll c406tlr
noncomputable def c406trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008ffdfff7002f3f43fd03f70fd33f73fd
noncomputable def c406trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3000f003c30f0ce3c0bf02c03b3ce
noncomputable def c406tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c406trl c406trr
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c406t⟩
theorem c406tll_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tll.values = true := by
  decide +kernel
theorem c406tlr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tlr.values = true := by
  decide +kernel
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c406tll c406tlr (by decide +kernel) c406tll_closed c406tlr_closed
theorem c406trl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406trl.values = true := by
  decide +kernel
theorem c406trr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406trr.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c406trl c406trr (by decide +kernel) c406trl_closed c406trr_closed
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 477580477
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f1300c400f100fc430cc000c330300c030f0cc
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf003f003b00030c00cc0020c0f400fd303f4c00e
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 2) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 2) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 483980477
noncomputable def c408tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ccc00c0c303033ccc
noncomputable def c408tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf002c0f80fdcfc4ff1ffc70fd
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c408t⟩
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  decide +kernel
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 487180477
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f1c3c43f130c4031c0c40f13f30cccf333c3000c0c303033fcc
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3fb3fec008ffdfff703e0ff4cfdf3f40fdffc4c3dc3f73fd
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 1) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 490380477
noncomputable def c410tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4fccff300313030ccc00c0c30f0c3ccc
noncomputable def c410tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3fc7ff103f43f1f0c40f1c3c73f1
noncomputable def c410tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c410tll c410tlr
noncomputable def c410trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ec008c02f008ffdf3f43fdcff7ffd
noncomputable def c410trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30033ffbffe000fcfef0fb0fe33fb3fe
noncomputable def c410tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c410trl c410trr
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c410t⟩
theorem c410tll_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tll.values = true := by
  decide +kernel
theorem c410tlr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tlr.values = true := by
  decide +kernel
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c410tll c410tlr (by decide +kernel) c410tll_closed c410tlr_closed
theorem c410trl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trl.values = true := by
  decide +kernel
theorem c410trr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410trr.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c410trl c410trr (by decide +kernel) c410trl_closed c410trr_closed
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 493580477
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1c0c40f1c3c4cccf330c0c00c0c30f030031
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3300f0fdc00b03e00f703dcfc4ff1ffc40fd
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 499980477
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f1c0c40f1ff33ccc3f300313030ff0ffc0cf000c0c30f3c0ccc
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8003c0fbffdc00b0fecff70fd0ff7ff1cfc4ff103f4ffd
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 1) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 503180477
noncomputable def c413tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4031c0c40f1f030ccc00c0c303033ccc
noncomputable def c413tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fdc00b03e3fc7ff1f3c43f1cfc40fd
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c413t⟩
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  decide +kernel
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 1728788477
noncomputable def c414tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0c40f1c3c4c0c00c0c300030031
noncomputable def c414tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c003033f3c2000b0020f08fc2
noncomputable def c414t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c414tl c414tr
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c414t⟩
theorem c414tl_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tl.values = true := by
  decide +kernel
theorem c414tr_closed : every (GhostNGram.checkLocal c414M c414S 1) c414tr.values = true := by
  decide +kernel
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c414tl c414tr (by decide +kernel) c414tl_closed c414tr_closed
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 3008788477
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f100f40fd00c703100c0c3030300f1
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf000c00f033f3c2030b0c20f08fc2
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 1) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 5568788477
noncomputable def c416tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c403100c0c303033031
noncomputable def c416tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033cfc2c0083c2cf08003
noncomputable def c416t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c416tl c416tr
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c416t⟩
theorem c416tl_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tl.values = true := by
  decide +kernel
theorem c416tr_closed : every (GhostNGram.checkLocal c416M c416S 1) c416tr.values = true := by
  decide +kernel
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c416tl c416tr (by decide +kernel) c416tl_closed c416tr_closed
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 11968788477
noncomputable def c417tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc0300ccf3c33f30cc3c333f0cccc33c300ccc33030000c030300f0c03f30
noncomputable def c417tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccfd30ff4c0fd030f400fd033f4c33133cc40c31000c4c031330c400f1
noncomputable def c417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c417tll c417tlr
noncomputable def c417trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c0c3303c300c0003c000c03030cf0800c200f08c30230008cc0233c083fc2
noncomputable def c417trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3cf33f3c0ccf0033cc0cf3333f0fc30003f0cc30fc0f00c3c0f0c0c0f
noncomputable def c417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200451) c417trl c417trr
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c417t⟩
theorem c417tll_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tll.values = true := by
  decide +kernel
theorem c417tlr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tlr.values = true := by
  decide +kernel
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c417tll c417tlr (by decide +kernel) c417tll_closed c417tlr_closed
theorem c417trl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trl.values = true := by
  decide +kernel
theorem c417trr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417trr.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200451) c417trl c417trr (by decide +kernel) c417trl_closed c417trr_closed
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 14528788477
noncomputable def c418t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc00303ff3c2c0083c23f080fd03c70f100c403030c0c0cc0c70fd
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c418t⟩
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  decide +kernel
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 23488788477
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fc00303ff3c2c0083c23f080fd03c70f100c403030c0c0cc0c70fd
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
