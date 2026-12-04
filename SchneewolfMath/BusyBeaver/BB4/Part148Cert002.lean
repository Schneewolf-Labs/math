import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part148
noncomputable def c359M : Machine 4 := unpackMachine4 16680996577
noncomputable def c359tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c033fcf00c033f0f0000c0f030fc0c00cf0
noncomputable def c359tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33300ccc33333c0cc3cc33f30c3033030cc
noncomputable def c359tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c359tlll c359tllr
noncomputable def c359tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f3c43cf1cf3c4f0f10c3c730f1fc3c7f331fc0c4f3310c0c73ccc3f333fccc3c0c400f1
noncomputable def c359tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c359tll c359tlr
noncomputable def c359trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0f8003e0c0f8f3320cccb3332fcccb30323cf37f3cd3c33403f10c33730cdfc3340332
noncomputable def c359trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33ffc03ff03fff33ecccf8f33e300ffc33e00cf8c33e3f0fbf03e0f0fb3c3eff0f8333e
noncomputable def c359tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c359trl c359trr
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c359t⟩
theorem c359tlll_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tlll.values = true := by
  decide +kernel
theorem c359tllr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tllr.values = true := by
  decide +kernel
theorem c359tll_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c359tlll c359tllr (by decide +kernel) c359tlll_closed c359tllr_closed
theorem c359tlr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tlr.values = true := by
  decide +kernel
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c359tll c359tlr (by decide +kernel) c359tll_closed c359tlr_closed
theorem c359trl_closed : every (GhostNGram.checkLocal c359M c359S 2) c359trl.values = true := by
  decide +kernel
theorem c359trr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359trr.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 2) c359tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c359trl c359trr (by decide +kernel) c359trl_closed c359trr_closed
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 2) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 23081316577
noncomputable def c360t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fccf200f83fe30c40f100c3c303030ccd
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c360t⟩
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 1) c360t.values = true := by
  decide +kernel
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 24870436577
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f133c7cf1f030c3100c3c303033c31
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303ffcf8cc3f30c33e00f8c3ef0f8f3e
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 25510436577
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fc03e0ff8cf330c40f100c3c303030ccd
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 1) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 615092577
noncomputable def c363tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0c0c33cf000c3c30fcc3ff0
noncomputable def c363tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c03e000cfcd3cc40f13334002
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c363t⟩
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tl.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 1) c363tr.values = true := by
  decide +kernel
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 1) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 1255092577
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31303030c3c33cf000c3c30fcc3ff0
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f300cc33303cc00203c4ccd3f3403e
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 103892577
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ff03033f3000c3c300cc3cf0
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00200f8ccd30c4f3103c4fcd
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 1) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 1) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 167892577
noncomputable def c366tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303030cf3c0ff0ffc0f30fcc3c3000c0c300cc0cf0
noncomputable def c366tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80030f34fcd00080f1033433100c4c313cc4ccd
noncomputable def c366t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c366tl c366tr
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c366t⟩
theorem c366tl_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tl.values = true := by
  decide +kernel
theorem c366tr_closed : every (GhostNGram.checkLocal c366M c366S 1) c366tr.values = true := by
  decide +kernel
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c366tl c366tr (by decide +kernel) c366tl_closed c366tr_closed
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 231892577
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0c0c33cf000c3c30fcc3ff0
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30200f8fcd3cc40f13334002
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 423892577
noncomputable def c368t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00200f8ccd3cc40f13f34f0c303030cf3c0030f0c3f30ffc0c31
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c368t⟩
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  decide +kernel
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 487892577
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cf0ffc0c0c0cc0f3000c0c30f0c3f30
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcd000803e03c40cd00c4c313cc4ccd
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 551892577
noncomputable def c370t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00200f8ccd3cc40f13f34f0c303030cf3c0030f0c3f30ffc0c31
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c370t⟩
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  decide +kernel
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 615892577
noncomputable def c371t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc00200f8ccd3cc40f13f34f0c303030cf3c0030f0c3f30ffc0c31
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c371t⟩
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  decide +kernel
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 743892577
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cf0ffc0c0c0cc0f3000c0c30f0c3f30
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f3400200f80cd30c4f3103c4ccd
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 807892577
noncomputable def c373t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc00200f8ccd3cc40f13f34f0c303030cf3c0030f0c3f30ffc0c31
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c373t⟩
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  decide +kernel
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 1063892577
noncomputable def c374tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cffc0c0cf0300f000c3c30fcc3cf0
noncomputable def c374tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c31f0c4fccfc30cccf333fcc
noncomputable def c374tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c374tll c374tlr
noncomputable def c374trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdffc4ccdf3343f103c4cf1f3c4ff1
noncomputable def c374trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf3efcfbc3e000803e30f833e
noncomputable def c374tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c374trl c374trr
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c374t⟩
theorem c374tll_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tll.values = true := by
  decide +kernel
theorem c374tlr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tlr.values = true := by
  decide +kernel
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c374tll c374tlr (by decide +kernel) c374tll_closed c374tlr_closed
theorem c374trl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trl.values = true := by
  decide +kernel
theorem c374trr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374trr.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c374trl c374trr (by decide +kernel) c374trl_closed c374trr_closed
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 1127892577
noncomputable def c375t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc00200f8ccd3cc40f13f34f0c303030cf3c0030f0c3f30ffc0c31
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c375t⟩
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  decide +kernel
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 1191892577
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31303030c3c33cf000c3c30fcc3ff0
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc03e00cc00203c4ccd3f340c2
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 1255892577
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31303030c3c33cf000c3c30fcc3ff0
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03303cc00203c4ccd3f3403e
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 105492577
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3000c3033cf000c3c30fcc3ff0
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c03200f8ccd30c4f3103c4fcd
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 169492577
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31303030c3c33cf000c3c30fcc3ff0
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c03200f8ccd03c400d0c34fcd
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 233492577
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc7c313cc7fccfc33ccc30c430c3033c0cf3c0030f0c3f30ffc0f0c
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf3efcfbc3e00f8c3e0cfbfcdf334fcdffc4cf1f3c4ff13334032
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 425492577
noncomputable def c381tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ff03033f3000c3c300cc3cf0
noncomputable def c381tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c03200f8ccd30c4f3103c4fcd
noncomputable def c381t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c381tl c381tr
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c381t⟩
theorem c381tl_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tl.values = true := by
  decide +kernel
theorem c381tr_closed : every (GhostNGram.checkLocal c381M c381S 1) c381tr.values = true := by
  decide +kernel
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c381tl c381tr (by decide +kernel) c381tl_closed c381tr_closed
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 489492577
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30ff0ffc0c0cfcc0cf000c3c300cc3cf0
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cfcd00c803e03c4ccd30c43313cc43cd
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 553492577
noncomputable def c383tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0c0c33cf000c3c30fcc3ff0
noncomputable def c383tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c33200f8fcd3cc40f13334032
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c383t⟩
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  decide +kernel
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 617492577
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31303030c3c33cf000c3c30fcc3ff0
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c0030c0c03203c4ccd3f3403e
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 745492577
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc03200f8ccd3cc40f13f34f0c303030cf3c0030f0c3f30ffc0c31
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 809492577
noncomputable def c386tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c0030c0c0c33cf000c3c30fcc3ff0
noncomputable def c386tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33f3403200f8f0d3cc40f13034ccd
noncomputable def c386t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c386tl c386tr
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386tl_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tl.values = true := by
  decide +kernel
theorem c386tr_closed : every (GhostNGram.checkLocal c386M c386S 1) c386tr.values = true := by
  decide +kernel
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c386tl c386tr (by decide +kernel) c386tl_closed c386tr_closed
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 873492577
noncomputable def c387tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3130c7c31f330f0cfc33fccf033ff03033f3000c3c30f3c030c
noncomputable def c387tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf80f3f0f803e30f8f3eff37ccd3f37ff103c7cf13334032
noncomputable def c387t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c387tl c387tr
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c387t⟩
theorem c387tl_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tl.values = true := by
  decide +kernel
theorem c387tr_closed : every (GhostNGram.checkLocal c387M c387S 1) c387tr.values = true := by
  decide +kernel
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c387tl c387tr (by decide +kernel) c387tl_closed c387tr_closed
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 1065492577
noncomputable def c388tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cffc0c0cf033cf000c3c30fcc03f0
noncomputable def c388tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c31f0c4fccfc30cccf333fcc
noncomputable def c388tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c388tll c388tlr
noncomputable def c388trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcdffc4ccdf3343f103c4cf1f3c4ff1
noncomputable def c388trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3efcfbc3e00c803e30f833e
noncomputable def c388tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c388trl c388trr
noncomputable def c388t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c388tl c388tr
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c388t⟩
theorem c388tll_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tll.values = true := by
  decide +kernel
theorem c388tlr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tlr.values = true := by
  decide +kernel
theorem c388tl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c388tll c388tlr (by decide +kernel) c388tll_closed c388tlr_closed
theorem c388trl_closed : every (GhostNGram.checkLocal c388M c388S 1) c388trl.values = true := by
  decide +kernel
theorem c388trr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388trr.values = true := by
  decide +kernel
theorem c388tr_closed : every (GhostNGram.checkLocal c388M c388S 1) c388tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c388trl c388trr (by decide +kernel) c388trl_closed c388trr_closed
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c388tl c388tr (by decide +kernel) c388tl_closed c388tr_closed
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 1129492577
noncomputable def c389tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c3033c0c0c33cf000c3c30fcc3ff0
noncomputable def c389tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7c313cc7fcc3333ccc3f30c31
noncomputable def c389tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c389tll c389tlr
noncomputable def c389trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf334ff133c7cf10fc7ff1
noncomputable def c389trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccf3efcfbc3e00c803e30f833e
noncomputable def c389tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c389trl c389trr
noncomputable def c389t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c389tl c389tr
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c389t⟩
theorem c389tll_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tll.values = true := by
  decide +kernel
theorem c389tlr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tlr.values = true := by
  decide +kernel
theorem c389tl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c389tll c389tlr (by decide +kernel) c389tll_closed c389tlr_closed
theorem c389trl_closed : every (GhostNGram.checkLocal c389M c389S 1) c389trl.values = true := by
  decide +kernel
theorem c389trr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389trr.values = true := by
  decide +kernel
theorem c389tr_closed : every (GhostNGram.checkLocal c389M c389S 1) c389tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c389trl c389trr (by decide +kernel) c389trl_closed c389trr_closed
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c389tl c389tr (by decide +kernel) c389tl_closed c389tr_closed
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 1193492577
noncomputable def c390tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31303030c3c33cf000c3c30fcc3ff0
noncomputable def c390tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03e03cc03203c4ccd3f343f2
noncomputable def c390t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c390tl c390tr
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390tl_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tl.values = true := by
  decide +kernel
theorem c390tr_closed : every (GhostNGram.checkLocal c390M c390S 1) c390tr.values = true := by
  decide +kernel
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c390tl c390tr (by decide +kernel) c390tl_closed c390tr_closed
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 1257492577
noncomputable def c391tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c30c0c0c33cf000c3c30fcc3ff0
noncomputable def c391tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03e03ccfcd3cc40f13334032
noncomputable def c391t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c391tl c391tr
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391tl_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tl.values = true := by
  decide +kernel
theorem c391tr_closed : every (GhostNGram.checkLocal c391M c391S 1) c391tr.values = true := by
  decide +kernel
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c391tl c391tr (by decide +kernel) c391tl_closed c391tr_closed
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 38468577
noncomputable def c392tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c3103c7c0c00c3c303030c31
noncomputable def c392tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf833e3cf8c3e3337ccd00fbc3e
noncomputable def c392t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c392tl c392tr
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c392t⟩
theorem c392tl_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tl.values = true := by
  decide +kernel
theorem c392tr_closed : every (GhostNGram.checkLocal c392M c392S 1) c392tr.values = true := by
  decide +kernel
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c392tl c392tr (by decide +kernel) c392tl_closed c392tr_closed
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 1318476577
noncomputable def c393tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c7c31f330c3103c4c0cf0300f000c3c30c3c0ccc
noncomputable def c393tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3ff3e0cf8f3e0c3c03e30f8ccd3fc7ff1f337c3e
noncomputable def c393t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c393tl c393tr
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c393t⟩
theorem c393tl_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tl.values = true := by
  decide +kernel
theorem c393tr_closed : every (GhostNGram.checkLocal c393M c393S 1) c393tr.values = true := by
  decide +kernel
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c393tl c393tr (by decide +kernel) c393tl_closed c393tr_closed
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 2598476577
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cccd00f8c3100c3c3030300f1
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 3878636577
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e0c3cccd00080c23030c3100c3c3000300f1
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 3878956577
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33340c200f8c3100c3c3030300f1
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 3879436577
noncomputable def c397tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c33ff03033f3000c3c300cc3cf0
noncomputable def c397tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3c200f8fcd3cc40f133340c2
noncomputable def c397t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c397tl c397tr
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c397t⟩
theorem c397tl_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tl.values = true := by
  decide +kernel
theorem c397tr_closed : every (GhostNGram.checkLocal c397M c397S 1) c397tr.values = true := by
  decide +kernel
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c397tl c397tr (by decide +kernel) c397tl_closed c397tr_closed
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 3879756577
noncomputable def c398tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313030f0c30c7cf000c3c30fcc3ff0
noncomputable def c398tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3c200f83023334fcd00080c2
noncomputable def c398t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c398tl c398tr
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398tl_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tl.values = true := by
  decide +kernel
theorem c398tr_closed : every (GhostNGram.checkLocal c398M c398S 1) c398tr.values = true := by
  decide +kernel
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c398tl c398tr (by decide +kernel) c398tl_closed c398tr_closed
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 3880236577
noncomputable def c399t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33340f200f8c3100c3c3030300f1
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  decide +kernel
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 3880396577
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c30f00c80f200f80f13034c0c00c3c3030c4ccd
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 3880556577
noncomputable def c401tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334c3100c3c303033c31
noncomputable def c401tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3cc3ec3c803ec0f830f
noncomputable def c401t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c401tl c401tr
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c401t⟩
theorem c401tl_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tl.values = true := by
  decide +kernel
theorem c401tr_closed : every (GhostNGram.checkLocal c401M c401S 1) c401tr.values = true := by
  decide +kernel
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c401tl c401tr (by decide +kernel) c401tl_closed c401tr_closed
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 3881036577
noncomputable def c402tll : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x2676dd89b099d37626c8674dd89b0945d6dd582510d3756214434dd5885175b756099c00d84c0000d374c0001d6dd30005000183000000030024b0000c0212c00030045f000183219c00d84c
noncomputable def c402tlr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x2510037d84025b754454616dd511402537544500900338b518400ce2d4614dd5114024000b190004dd1404001b7450145f75b91d001434e47445f0d391d0015d6e4740000031405184000b19
noncomputable def c402tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 144379961964) c402tll c402tlr
noncomputable def c402trl : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0xc6dd6d48031375b524564dd6d4803000d33a0004e42458001b909164560034ce9185d6e7914610d39e44025d6e7918516dd7e24945375f898514dd7e24945b75f890090d39e44000018916
noncomputable def c402trr : GhostNGram.LocalTree 4 := unpackTree4 2 6 5 16 0x8517545a1e1443396872517545a1c001d50c274617624678000338c272510ce5a1d18436119e8516e485f802436119e8514e485f894401a17e85100685f894539217e2516e485f8025d8919e
noncomputable def c402tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 74519632722) c402trl c402trr
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 6 142874828641) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 2 6 0x6dd4dd75b0d3003000), (unpackWindows 5 2 6 0x461851251009000), c402t⟩
theorem c402tll_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tll.values = true := by
  decide +kernel
theorem c402tlr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tlr.values = true := by
  decide +kernel
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 144379961964) c402tll c402tlr (by decide +kernel) c402tll_closed c402tlr_closed
theorem c402trl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402trl.values = true := by
  decide +kernel
theorem c402trr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402trr.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 74519632722) c402trl c402trr (by decide +kernel) c402trl_closed c402trr_closed
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 6 142874828641) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 3881196577
noncomputable def c403tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f13fc4cf1f0c40f1f3c4cccf330c0c00c3c30f030c31
noncomputable def c403tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3ff3e0cf8f3e0c3c03e30f80f23337ccdc3cbc3e
noncomputable def c403t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c403tl c403tr
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c403t⟩
theorem c403tl_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tl.values = true := by
  decide +kernel
theorem c403tr_closed : every (GhostNGram.checkLocal c403M c403S 1) c403tr.values = true := by
  decide +kernel
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c403tl c403tr (by decide +kernel) c403tl_closed c403tr_closed
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 3881356577
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c0f20fc803e30c40f100c3c303030ccd
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 5350476577
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f333403e030cc3100c3c3030300f1
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 5542476577
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c33ff03033f3000c3c300cc3cf0
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c0c30f0cfcd3cc40f1333403e
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 5990476577
noncomputable def c407tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f13334c3100c3c303033c31
noncomputable def c407tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3f0f3c0f8c3e03cc30f
noncomputable def c407t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c407tl c407tr
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c407t⟩
theorem c407tl_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tl.values = true := by
  decide +kernel
theorem c407tr_closed : every (GhostNGram.checkLocal c407M c407S 1) c407tr.values = true := by
  decide +kernel
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c407tl c407tr (by decide +kernel) c407tl_closed c407tr_closed
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 6182476577
noncomputable def c408tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0c3c30ff0ffc0c0c03c3cf000c3c30fcc03f0
noncomputable def c408tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4f31fcc40f1ff30c313333ccc3f33c31
noncomputable def c408tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c408tll c408tlr
noncomputable def c408trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8fcdff3403e3337ccd0fc4ff1ffc43cd
noncomputable def c408trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3f3f30c3cf0f03cf0f33cfbf3e0ccc3f3
noncomputable def c408tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c408trl c408trr
noncomputable def c408t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c408tl c408tr
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c408t⟩
theorem c408tll_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tll.values = true := by
  decide +kernel
theorem c408tlr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tlr.values = true := by
  decide +kernel
theorem c408tl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c408tll c408tlr (by decide +kernel) c408tll_closed c408tlr_closed
theorem c408trl_closed : every (GhostNGram.checkLocal c408M c408S 1) c408trl.values = true := by
  decide +kernel
theorem c408trr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408trr.values = true := by
  decide +kernel
theorem c408tr_closed : every (GhostNGram.checkLocal c408M c408S 1) c408tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c408trl c408trr (by decide +kernel) c408trl_closed c408trr_closed
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c408tl c408tr (by decide +kernel) c408tl_closed c408tr_closed
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 7718476577
noncomputable def c409t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf830f3334f3103c4fcd3c33ff03033f3000c3c30f3c0c31
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c409t⟩
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 1) c409t.values = true := by
  decide +kernel
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 9382476577
noncomputable def c410tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cf3c3ff03030f3000c0c30f0c3f30
noncomputable def c410tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f3f3403e0c0c0cd30c4f3103c4ccd
noncomputable def c410t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c410tl c410tr
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c410t⟩
theorem c410tl_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tl.values = true := by
  decide +kernel
theorem c410tr_closed : every (GhostNGram.checkLocal c410M c410S 1) c410tr.values = true := by
  decide +kernel
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 1) c410t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c410tl c410tr (by decide +kernel) c410tl_closed c410tr_closed
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 10022476577
noncomputable def c411tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c33f0cffc0c0cf033f3003c3c3000c0c303cc3cf0
noncomputable def c411tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4f31fcc40f100c4c31f330fccff33c31
noncomputable def c411tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c411tll c411tlr
noncomputable def c411trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3ef334fcdff37c0d033400d3fc7ff13034ccd
noncomputable def c411trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30f00cc3330cf8f3efcf800f
noncomputable def c411tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c411trl c411trr
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c411t⟩
theorem c411tll_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tll.values = true := by
  decide +kernel
theorem c411tlr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tlr.values = true := by
  decide +kernel
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c411tll c411tlr (by decide +kernel) c411tll_closed c411tlr_closed
theorem c411trl_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trl.values = true := by
  decide +kernel
theorem c411trr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411trr.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 1) c411tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c411trl c411trr (by decide +kernel) c411trl_closed c411trr_closed
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 1) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 10278636577
noncomputable def c412t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c00200f8ccd3cc40f13f34f0cffc0c0cfcc0030f0c0330f3c0c31
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c412t⟩
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 1) c412t.values = true := by
  decide +kernel
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 10278956577
noncomputable def c413tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c413tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3037cf13fc7ff1fcc40f130c7c313cc4cf1
noncomputable def c413tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c413tll c413tlr
noncomputable def c413trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f80c20f0803eff340023337ccd3f34302
noncomputable def c413trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f003c30f3c3c0fe0cf8f3efcf83fe
noncomputable def c413tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c413trl c413trr
noncomputable def c413t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c413tl c413tr
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c413t⟩
theorem c413tll_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tll.values = true := by
  decide +kernel
theorem c413tlr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tlr.values = true := by
  decide +kernel
theorem c413tl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c413tll c413tlr (by decide +kernel) c413tll_closed c413tlr_closed
theorem c413trl_closed : every (GhostNGram.checkLocal c413M c413S 1) c413trl.values = true := by
  decide +kernel
theorem c413trr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413trr.values = true := by
  decide +kernel
theorem c413tr_closed : every (GhostNGram.checkLocal c413M c413S 1) c413tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c413trl c413trr (by decide +kernel) c413trl_closed c413trr_closed
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 1) c413t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c413tl c413tr (by decide +kernel) c413tl_closed c413tr_closed
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 10279436577
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f000803e3334f3103c4fcd3c33ff03033f3000c3c30f3c0c31
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 10279756577
noncomputable def c415t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f000803e3334f3103c4fcd3c33ff03033f3000c3c30f3c0c31
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c415t⟩
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 1) c415t.values = true := by
  decide +kernel
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 10280396577
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f00c803e3334f3103c4fcd3c33ff03033f3000c3c30f3c0c31
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 10280556577
noncomputable def c417tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c417tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff1f037f0dfcc40f130c7c313cc7cf1
noncomputable def c417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c417tll c417tlr
noncomputable def c417trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbf32f3cbff230cbc323f37fcd00c8f32
noncomputable def c417trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0ff3fbffef0f8f3efcf8c0f
noncomputable def c417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c417trl c417trr
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c417t⟩
theorem c417tll_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tll.values = true := by
  decide +kernel
theorem c417tlr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tlr.values = true := by
  decide +kernel
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c417tll c417tlr (by decide +kernel) c417tll_closed c417tlr_closed
theorem c417trl_closed : every (GhostNGram.checkLocal c417M c417S 1) c417trl.values = true := by
  decide +kernel
theorem c417trr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417trr.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 1) c417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c417trl c417trr (by decide +kernel) c417trl_closed c417trr_closed
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 1) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 10281036577
noncomputable def c418tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cffc0c0cf0300f000c3c30fcc3cf0
noncomputable def c418tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0c4f31fcc7fcc3333ccc3f30c31
noncomputable def c418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c418tll c418tlr
noncomputable def c418trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32f334fcdff37ff1f3c43f13fc4ccd
noncomputable def c418trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cf3e30fbc3e0cfbf3e
noncomputable def c418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c418trl c418trr
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c418t⟩
theorem c418tll_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tll.values = true := by
  decide +kernel
theorem c418tlr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tlr.values = true := by
  decide +kernel
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c418tll c418tlr (by decide +kernel) c418tll_closed c418tlr_closed
theorem c418trl_closed : every (GhostNGram.checkLocal c418M c418S 1) c418trl.values = true := by
  decide +kernel
theorem c418trr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418trr.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 1) c418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c418trl c418trr (by decide +kernel) c418trl_closed c418trr_closed
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 1) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 10281196577
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f00c803e3334f3103c4fcd3c33ff03033f3000c3c30f3c0c31
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 10281356577
noncomputable def c420tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4c0c3c33cf000c3c30fcc3ff0
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3f200f803203c4ccd3f340f2
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c420t⟩
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tl.values = true := by
  decide +kernel
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 1) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 1) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 11942476577
noncomputable def c421t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f00f80033334f3103c4fcd3c33ff03033f3000c3c30f3c0c31
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c421t⟩
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  decide +kernel
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 12582476577
noncomputable def c422tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0c03c3cf000c3c30fcc3ff0
noncomputable def c422tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13cc7f3103c4c31f330fccff33c31
noncomputable def c422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c422tll c422tlr
noncomputable def c422trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fbfcd00f8c3e3337ccd0fc4ff1ffc4fcd
noncomputable def c422trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03c30f3c3c00f3cfbf3e00ccc0f
noncomputable def c422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c422trl c422trr
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c422t⟩
theorem c422tll_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tll.values = true := by
  decide +kernel
theorem c422tlr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tlr.values = true := by
  decide +kernel
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c422tll c422tlr (by decide +kernel) c422tll_closed c422tlr_closed
theorem c422trl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trl.values = true := by
  decide +kernel
theorem c422trr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422trr.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c422trl c422trr (by decide +kernel) c422trl_closed c422trr_closed
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 14502476577
noncomputable def c423tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c3fc3ff03030cf000c3c30fcc3cf0
noncomputable def c423tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc03e0c0c3cd3cc40f13334fcd
noncomputable def c423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c423tl c423tr
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c423t⟩
theorem c423tl_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tl.values = true := by
  decide +kernel
theorem c423tr_closed : every (GhostNGram.checkLocal c423M c423S 1) c423tr.values = true := by
  decide +kernel
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c423tl c423tr (by decide +kernel) c423tl_closed c423tr_closed
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 15142476577
noncomputable def c424tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf030ff0ffc0c0c03c0cf000c3c30fcc3cf0
noncomputable def c424tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3130c7c313cc4fccfc30cccf333fcc
noncomputable def c424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c424tll c424tlr
noncomputable def c424trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff37ccd0f34fcd3fc7ff133c7cf10fc4ccd
noncomputable def c424trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0ccc33f3cfcf3e30fbc3e0cfbf3e
noncomputable def c424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c424trl c424trr
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c424t⟩
theorem c424tll_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tll.values = true := by
  decide +kernel
theorem c424tlr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tlr.values = true := by
  decide +kernel
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c424tll c424tlr (by decide +kernel) c424tll_closed c424tlr_closed
theorem c424trl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424trl.values = true := by
  decide +kernel
theorem c424trr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424trr.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c424trl c424trr (by decide +kernel) c424trl_closed c424trr_closed
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 15398476577
noncomputable def c425tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7c3103c7c0c00c3c303030c31
noncomputable def c425tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3e3337ccd00fbc3e
noncomputable def c425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c425tl c425tr
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c425t⟩
theorem c425tl_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tl.values = true := by
  decide +kernel
theorem c425tr_closed : every (GhostNGram.checkLocal c425M c425S 1) c425tr.values = true := by
  decide +kernel
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c425tl c425tr (by decide +kernel) c425tl_closed c425tr_closed
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 16678636577
noncomputable def c426tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4c31f0c40f1c030c0c00c3030f0c3c0c
noncomputable def c426tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ef0f833f330bcc2f334c02f00803e
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c426t⟩
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tl.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 1) c426tr.values = true := by
  decide +kernel
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 1) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 16678956577
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f330803ec0f80f1c3c4c0c00c3c3030c4ccd
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 1) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 16679436577
noncomputable def c428tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc31303030c3c33cf000c3c30fcc3ff0
noncomputable def c428tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfc200f800203c4ccd3f34cc2
noncomputable def c428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c428tl c428tr
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c428t⟩
theorem c428tl_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tl.values = true := by
  decide +kernel
theorem c428tr_closed : every (GhostNGram.checkLocal c428M c428S 1) c428tr.values = true := by
  decide +kernel
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c428tl c428tr (by decide +kernel) c428tl_closed c428tr_closed
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 16679756577
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340f133c7cf1f030c3100c3c303033c31
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff3e0cfcf3ff0f833ef30803e30f8f3e
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 16679916577
noncomputable def c430t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3334cc200f8c3100c3c3030300f1
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c430t⟩
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 1) c430t.values = true := by
  decide +kernel
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 16680236577
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3337c3103c7c0c00c3c303030c31
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3e33cbcf200fbc3e
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 1) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 16680396577
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c7c0d3334c3100c3c303033c31
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3f33cbcf200fbc3f
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 16680556577
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f00f8cf2f3cbc3e3337c3103c4c0c00c3c3030c7ccd
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 16681036577
noncomputable def c434tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0c03c3cf000c3c30fcc3ff0
noncomputable def c434tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4f31fcc40f1ff30c31f3303cc3f33c31
noncomputable def c434tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c434tll c434tlr
noncomputable def c434trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbfcd0cc8cf23337ccd0fc4ff1ffc4fcd
noncomputable def c434trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfff3e0cfcf3ff0f833effc803e30f8f3e
noncomputable def c434tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c434trl c434trr
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c434t⟩
theorem c434tll_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tll.values = true := by
  decide +kernel
theorem c434tlr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tlr.values = true := by
  decide +kernel
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c434tll c434tlr (by decide +kernel) c434tll_closed c434tlr_closed
theorem c434trl_closed : every (GhostNGram.checkLocal c434M c434S 1) c434trl.values = true := by
  decide +kernel
theorem c434trr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434trr.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 1) c434tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c434trl c434trr (by decide +kernel) c434trl_closed c434trr_closed
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 16681356577
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccf200f83fe30c40f100c3c303030ccd
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 16681516577
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf200fbc323337ccd33cbc3103c4c0c00c3c3030c7c0d
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc33f3cfcc3f33fbcfef0fff3f
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 18150476577
noncomputable def c437t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff33f00fb03e330c0f1c3c4c0c00c3c3030c4ccd
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c437t⟩
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 1) c437t.values = true := by
  decide +kernel
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 18470476577
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccdf3340f133c7cf1f030c3100c3c303033c31
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffcc30cfcf3f3cfbf3e30fbc3e0cf8cc3
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 18790476577
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f33cc03ef0fbcf33337c3103c4c0c00c3c3030c7ccd
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 19110476577
noncomputable def c440t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc03e0ff8cf330c40f100c3c303030ccd
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c440t⟩
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  decide +kernel
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 20518636577
noncomputable def c441tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33ff03033c0c03c3cf000c3c30fcc03f0
noncomputable def c441tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3130c7c313cc4fcc0330cccf333fcc
noncomputable def c441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c441tll c441tlr
noncomputable def c441trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f34ff133c7cf10fc7ff1
noncomputable def c441trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffcf833f3cfc33e00f8c3ef0f8f3e
noncomputable def c441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c441trl c441trr
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c441t⟩
theorem c441tll_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tll.values = true := by
  decide +kernel
theorem c441tlr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tlr.values = true := by
  decide +kernel
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c441tll c441tlr (by decide +kernel) c441tll_closed c441tlr_closed
theorem c441trl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441trl.values = true := by
  decide +kernel
theorem c441trr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441trr.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c441trl c441trr (by decide +kernel) c441trl_closed c441trr_closed
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 20518796577
noncomputable def c442tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cffc0c0cf0300f000c3c30fcc3cf0
noncomputable def c442tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3130c7c313cc4fcc0330cccf333fcc
noncomputable def c442tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c442tll c442tlr
noncomputable def c442trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f34ff133c7cf10fc7ff1
noncomputable def c442trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffcf833f3cfc33e00f8c3ef0f8f3e
noncomputable def c442tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c442trl c442trr
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c442t⟩
theorem c442tll_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tll.values = true := by
  decide +kernel
theorem c442tlr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tlr.values = true := by
  decide +kernel
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c442tll c442tlr (by decide +kernel) c442tll_closed c442tlr_closed
theorem c442trl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442trl.values = true := by
  decide +kernel
theorem c442trr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442trr.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c442trl c442trr (by decide +kernel) c442trl_closed c442trr_closed
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 20518956577
noncomputable def c443tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c0330c0cf030f0c03c3cf000c3c30fcc3ff0
noncomputable def c443tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7f3103c4cf130c7c31f330fccff30f31
noncomputable def c443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c443tll c443tlr
noncomputable def c443trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c200fbfcd0c080c23337ccdffc4c0d3c34fcd
noncomputable def c443trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc03f0cfcf3ffcf80fef0f833e3cf83fe
noncomputable def c443tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c443trl c443trr
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c443t⟩
theorem c443tll_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tll.values = true := by
  decide +kernel
theorem c443tlr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tlr.values = true := by
  decide +kernel
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c443tll c443tlr (by decide +kernel) c443tll_closed c443tlr_closed
theorem c443trl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443trl.values = true := by
  decide +kernel
theorem c443trr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443trr.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c443trl c443trr (by decide +kernel) c443trl_closed c443trr_closed
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 20519436577
noncomputable def c444tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cffc0c0cf0300f000c3c30fcc3cf0
noncomputable def c444tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3130c7c313cc4fcc0330cccf333fcc
noncomputable def c444tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c444tll c444tlr
noncomputable def c444trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f34ff133c7cf10fc7ff1
noncomputable def c444trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffcf833f3cfc33e00f8c3ef0f8f3e
noncomputable def c444tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c444trl c444trr
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c444t⟩
theorem c444tll_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tll.values = true := by
  decide +kernel
theorem c444tlr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tlr.values = true := by
  decide +kernel
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c444tll c444tlr (by decide +kernel) c444tll_closed c444tlr_closed
theorem c444trl_closed : every (GhostNGram.checkLocal c444M c444S 1) c444trl.values = true := by
  decide +kernel
theorem c444trr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444trr.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 1) c444tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c444trl c444trr (by decide +kernel) c444trl_closed c444trr_closed
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 20519756577
noncomputable def c445tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0c03c3cf000c3c30fcc3ff0
noncomputable def c445tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0c4f31fcc7fcc3333ccc3f30c31
noncomputable def c445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c445tll c445tlr
noncomputable def c445trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2f334fcdff37ff1f3c43f13fc4ccd
noncomputable def c445trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffcf833f3cfc33e00f8c3ef0f8f3e
noncomputable def c445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c445trl c445trr
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c445t⟩
theorem c445tll_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tll.values = true := by
  decide +kernel
theorem c445tlr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tlr.values = true := by
  decide +kernel
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c445tll c445tlr (by decide +kernel) c445tll_closed c445tlr_closed
theorem c445trl_closed : every (GhostNGram.checkLocal c445M c445S 1) c445trl.values = true := by
  decide +kernel
theorem c445trr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445trr.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 1) c445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c445trl c445trr (by decide +kernel) c445trl_closed c445trr_closed
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 1) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 20520396577
noncomputable def c446tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cffc0c0cf0300f000c3c30fcc3cf0
noncomputable def c446tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3130c7c313cc4fcc0330cccf333fcc
noncomputable def c446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c446tll c446tlr
noncomputable def c446trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f34ff133c7cf10fc7ff1
noncomputable def c446trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffcf833f3cfc33e00f8c3ef0f8f3e
noncomputable def c446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c446trl c446trr
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c446t⟩
theorem c446tll_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tll.values = true := by
  decide +kernel
theorem c446tlr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tlr.values = true := by
  decide +kernel
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c446tll c446tlr (by decide +kernel) c446tll_closed c446tlr_closed
theorem c446trl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446trl.values = true := by
  decide +kernel
theorem c446trr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446trr.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c446trl c446trr (by decide +kernel) c446trl_closed c446trr_closed
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 20520556577
noncomputable def c447tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c0330c0cf030f0c03c3cf000c3c30fcc3ff0
noncomputable def c447tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf10fc7f3103c4cf130c7c31f330fccff30f31
noncomputable def c447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c447tll c447tlr
noncomputable def c447trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff200fbfcd0cc8cf23337ccdffc7c0dfc34fcd
noncomputable def c447trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ffcfbcfef0f833e3cfbffe
noncomputable def c447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c447trl c447trr
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c447t⟩
theorem c447tll_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tll.values = true := by
  decide +kernel
theorem c447tlr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tlr.values = true := by
  decide +kernel
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c447tll c447tlr (by decide +kernel) c447tll_closed c447tlr_closed
theorem c447trl_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trl.values = true := by
  decide +kernel
theorem c447trr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447trr.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 1) c447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c447trl c447trr (by decide +kernel) c447trl_closed c447trr_closed
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 1) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 20521036577
noncomputable def c448tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cffc0c0cf0300f000c3c30fcc3cf0
noncomputable def c448tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3130c7c313cc4fcc0330cccf333fcc
noncomputable def c448tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c448tll c448tlr
noncomputable def c448trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f34ff133c7cf10fc7ff1
noncomputable def c448trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffcf833f3cfc33e00f8c3ef0f8f3e
noncomputable def c448tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c448trl c448trr
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c448t⟩
theorem c448tll_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tll.values = true := by
  decide +kernel
theorem c448tlr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tlr.values = true := by
  decide +kernel
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c448tll c448tlr (by decide +kernel) c448tll_closed c448tlr_closed
theorem c448trl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448trl.values = true := by
  decide +kernel
theorem c448trr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448trr.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c448trl c448trr (by decide +kernel) c448trl_closed c448trr_closed
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 20521196577
noncomputable def c449tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cffc0c0cf0300f000c3c30fcc3cf0
noncomputable def c449tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3130c7c313cc4fcc0330cccf333fcc
noncomputable def c449tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c449tll c449tlr
noncomputable def c449trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcd3337ccd3f34ff133c7cf10fc7ff1
noncomputable def c449trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffcf833f3cfc33e00f8c3ef0f8f3e
noncomputable def c449tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c449trl c449trr
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c449t⟩
theorem c449tll_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tll.values = true := by
  decide +kernel
theorem c449tlr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tlr.values = true := by
  decide +kernel
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c449tll c449tlr (by decide +kernel) c449tll_closed c449tlr_closed
theorem c449trl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trl.values = true := by
  decide +kernel
theorem c449trr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449trr.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c449trl c449trr (by decide +kernel) c449trl_closed c449trr_closed
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 20521356577
noncomputable def c450tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30c0cf030f0c03c3cf000c3c30fcc3ff0
noncomputable def c450tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0c4f31fcc7fcc3333ccc3f30c31
noncomputable def c450tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c450tll c450tlr
noncomputable def c450trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8fcdff34332ffc4ccdf3c43f13fc7ccd
noncomputable def c450trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ffcf833f3cfc33e00f8c3ef0f8f3e
noncomputable def c450tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c450trl c450trr
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c450t⟩
theorem c450tll_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tll.values = true := by
  decide +kernel
theorem c450tlr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tlr.values = true := by
  decide +kernel
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c450tll c450tlr (by decide +kernel) c450tll_closed c450tlr_closed
theorem c450trl_closed : every (GhostNGram.checkLocal c450M c450S 1) c450trl.values = true := by
  decide +kernel
theorem c450trr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450trr.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 1) c450tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c450trl c450trr (by decide +kernel) c450trl_closed c450trr_closed
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 21798476577
noncomputable def c451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf833f3334f3103c4fcd3c33ff03033f3000c3c30f3c0c31
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c451t⟩
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  decide +kernel
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 23078636577
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cffc000c3033f3000c3c300cc3cf0
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f00080c200f8ccd30c4f3103c4fcd
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 1) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 23078956577
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf034ff1ffc4c0d03c4cf1f0c4f31fcc7cf1
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c453tll c453tlr
noncomputable def c453trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf803e30fbc3e3f37fcdfc34ccdf3340c2
noncomputable def c453trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff3f803ffcf80fe33f8c3f
noncomputable def c453tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c453trl c453trr
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453trl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trl.values = true := by
  decide +kernel
theorem c453trr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453trr.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c453trl c453trr (by decide +kernel) c453trl_closed c453trr_closed
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 23079116577
noncomputable def c454t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc03e00fcfcd03c4ccd0308c313030f0cf3c0030f0c3f30ffc0f31
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  decide +kernel
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 23079436577
noncomputable def c455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc0c200f8ccd3cc40f13f34f0cffc0c0cfcc0030f0c0330f3c0c31
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c455t⟩
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  decide +kernel
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 23079756577
noncomputable def c456tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c4c0c3c33cf000c3c30fcc3ff0
noncomputable def c456tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc0c200f800203c4ccd3f34302
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c456t⟩
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tl.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 1) c456tr.values = true := by
  decide +kernel
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 1) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 23080236577
noncomputable def c457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f03c803e3334f3103c4fcd3c33ff03033f3000c3c30f3c0c31
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  decide +kernel
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 23080396577
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf313030f0c30c7cf000c3c30fcc3ff0
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc03e00fcfcd3034f0d33340f2
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 23080556577
noncomputable def c459tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf333c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c459tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0df3c7ff13037f3130c7c313cc40f1
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c459tll c459tlr
noncomputable def c459trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf803e30fbc3e3f37fcdfc34ccdf3340f2
noncomputable def c459trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cfc03f03f8cfef3f8c3f
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c459t⟩
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tll.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tlr.values = true := by
  decide +kernel
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trl.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459trr.values = true := by
  decide +kernel
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 1) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 23080716577
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f0c30c4f31f3c3ff000c3c30fcc0c0c
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03f30fc33f03c803e3c34ccd3f340fe
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 23081036577
noncomputable def c461tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3333cccf030f0cfc303f0ffc3f3000c3c30f3c0c0c
noncomputable def c461tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f13cc7f31ff30c31f0c40f1
noncomputable def c461tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c461tll c461tlr
noncomputable def c461trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbfcd03c803e3337ccdf034f0dfc34fcd
noncomputable def c461trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f33fbcfe3cfbf3e03f803f
noncomputable def c461tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c461trl c461trr
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c461t⟩
theorem c461tll_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tll.values = true := by
  decide +kernel
theorem c461tlr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tlr.values = true := by
  decide +kernel
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c461tll c461tlr (by decide +kernel) c461tll_closed c461tlr_closed
theorem c461trl_closed : every (GhostNGram.checkLocal c461M c461S 1) c461trl.values = true := by
  decide +kernel
theorem c461trr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461trr.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 1) c461tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c461trl c461trr (by decide +kernel) c461trl_closed c461trr_closed
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 1) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 23081196577
noncomputable def c462tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf333c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c462tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f13cc7f31ff30c31f0c40f1
noncomputable def c462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c462tll c462tlr
noncomputable def c462trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbfcd03c803e3337ccdf034f0dfc34fcd
noncomputable def c462trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33f33fbcfe3cfbf3e03f803f
noncomputable def c462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c462trl c462trr
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c462t⟩
theorem c462tll_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tll.values = true := by
  decide +kernel
theorem c462tlr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tlr.values = true := by
  decide +kernel
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c462tll c462tlr (by decide +kernel) c462tll_closed c462tlr_closed
theorem c462trl_closed : every (GhostNGram.checkLocal c462M c462S 1) c462trl.values = true := by
  decide +kernel
theorem c462trr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462trr.values = true := by
  decide +kernel
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 1) c462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c462trl c462trr (by decide +kernel) c462trl_closed c462trr_closed
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 1) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 23081356577
noncomputable def c463t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc3f200f8fcd03c4ccd03c8c313030f0cf3c0030f0c3f30ffc0f31
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c463t⟩
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 1) c463t.values = true := by
  decide +kernel
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 24550476577
noncomputable def c464tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c464tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0d3334ff1ffc4c0d03c4cf1f0c4f31fcc7cf1
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c464tll c464tlr
noncomputable def c464trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe030cf3efcf80fe30fbc3e3f37fcd00f833e
noncomputable def c464trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff00fc33f3cfccff
noncomputable def c464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c464trl c464trr
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c464t⟩
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tll.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tlr.values = true := by
  decide +kernel
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464trl_closed : every (GhostNGram.checkLocal c464M c464S 1) c464trl.values = true := by
  decide +kernel
theorem c464trr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464trr.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 1) c464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c464trl c464trr (by decide +kernel) c464trl_closed c464trr_closed
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 1) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 24742476577
noncomputable def c465t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfc03e030cccd3cc40f13f34f0cffc0c0cfcc0030f0c0330f3c0c31
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c465t⟩
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 1) c465t.values = true := by
  decide +kernel
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 25190476577
noncomputable def c466tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccff33c0c3c33f0cf3c3ff000c3c30fcc0c0c
noncomputable def c466tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337c0dfc34ccd03c7cf1f0c4f31fcc7ff1
noncomputable def c466tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c466tll c466tlr
noncomputable def c466trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccfe3ff80f3f0f8f3eff3403e30fbf3e
noncomputable def c466trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0fff0fc33f3cfccff
noncomputable def c466tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c466trl c466trr
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c466t⟩
theorem c466tll_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tll.values = true := by
  decide +kernel
theorem c466tlr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tlr.values = true := by
  decide +kernel
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c466tll c466tlr (by decide +kernel) c466tll_closed c466tlr_closed
theorem c466trl_closed : every (GhostNGram.checkLocal c466M c466S 1) c466trl.values = true := by
  decide +kernel
theorem c466trr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466trr.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 1) c466tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c466trl c466trr (by decide +kernel) c466trl_closed c466trr_closed
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 1) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 25382476577
noncomputable def c467tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0c3330c0cf030f0cf3c03f000c3c30fcc3ff0
noncomputable def c467tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc40f133c7cf1f0c4f313f33fcc30c7f31
noncomputable def c467tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c467tll c467tlr
noncomputable def c467trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3efcf8c3ef0f833e3f37fcdffc4ccdf33403e
noncomputable def c467trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffffcfc0ff0fcc33f3cfccff
noncomputable def c467tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c467trl c467trr
noncomputable def c467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c467tl c467tr
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c467t⟩
theorem c467tll_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tll.values = true := by
  decide +kernel
theorem c467tlr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tlr.values = true := by
  decide +kernel
theorem c467tl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c467tll c467tlr (by decide +kernel) c467tll_closed c467tlr_closed
theorem c467trl_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trl.values = true := by
  decide +kernel
theorem c467trr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467trr.values = true := by
  decide +kernel
theorem c467tr_closed : every (GhostNGram.checkLocal c467M c467S 1) c467tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c467trl c467trr (by decide +kernel) c467trl_closed c467trr_closed
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 1) c467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c467tl c467tr (by decide +kernel) c467tl_closed c467tr_closed
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 3881076577
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1c3c4cfdf3c0c0c00c3c3033c0c31
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc0fbc0f333f032cff4ffdfff403e
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 1) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 1) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 3881396577
noncomputable def c469t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f3ffbffe00f8cf2f3c83fef3f40f133f4c0c00c3c3030c7032
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c469t⟩
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 1) c469t.values = true := by
  decide +kernel
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 7718516577
noncomputable def c470t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03ccfd00f8c3100c3c3030300f1
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c470t⟩
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 1) c470t.values = true := by
  decide +kernel
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 9382516577
noncomputable def c471t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03ccfd00fbc0330c40f100c3c303030c3d
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c471t⟩
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  decide +kernel
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 10022516577
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4c31f0c40f1f030ccc00c3c303033ccc
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f03c33e3cfbf3e00f8c3ef0f4cfdf3f7c3e
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 11942516577
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c03e000c00f30c40f100c3c303030cfd
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 12582516577
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c31f0c40f13033c0c00c3c3003c0ccc
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c033003cc0f30fbc3e33f7cfd00f833e
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 1) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 1) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 16681076577
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c31f0c40f1f030ccc00c3c303033ccc
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc33e3cfbf3e00f8c3e33f7cfdf0cbc3e
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 1) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 1) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 18342516577
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00fc3f30fbcfd00fbc3e03c4c31f0c4c0c00c3c30f030cfd
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 1) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 18982516577
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c31f0c40f1f030ccc00c3c303033ccc
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcf3efcfbc3330fbc3e33f7cfd00f833e
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 20518516577
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c4c31f0c40f1f030ccc00c3c303033ccc
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0cf8f3efcf8c3e33f7cfd00fbc3e
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 23462516577
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c7c0c00c3c303030c31
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfef00fc3ef3f403e30f8cfe
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 23654516577
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fccfe00f80fef3f8cfd30f7c3d30c4030f0c0c0c03c7cfd
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 24102516577
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c7c3df0c40f133c4cccf330c0c00c3c30f030c31
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0fff3e33fbcfef0f833ef3f403e30f8f3e
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 24294516577
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef0f4cfdf3f4c3100c3c3030300f1
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffffef3f83fe3ffbc33
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 24550516577
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc03ff00ff80fc33c0fc00f10c3f4300c000c0f0300c0c4003e
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 2) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 24742516577
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3103c4c0c3c30c31fcc3cf000c3c300cc3ff0
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fff3f3ff403e0f0ccff
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 25190516577
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffe03fcc003e3cff4fffd0cff800f10c3f4300c000c0f0300c0c4f0fd
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcf0fffc0fc30fffc3fcf3ff
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 25382516577
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc7cf10fc40f130c7c3133c4fcc3333ccc3030030f0c03f0f033fcc
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3f3f0ffcff3cfbc3e0cf803e33f7cfd30fbf3e
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 1) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 231172577
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0c3fe030c03e3ff430203f8c3d30c40f10330030f0c0c0c0f30cfd
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 615172577
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc313030f0c0f33cf000c3c30fcc3ff0
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3000c303030c30203c4cfd3ff403e
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 871172577
noncomputable def c489tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff133c7cf1f0c7fcc30c40f10f30cccf330c0c00c3c30f030fcc
noncomputable def c489tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ff80f3fcf833e3cf8cfe30f830200fbcfdf0f4cfdfff7c3e
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c489t⟩
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tl.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 1) c489tr.values = true := by
  decide +kernel
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 1255172577
noncomputable def c490t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fcccfd0c0803e0f30c3100c3c3030300f1
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c490t⟩
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  decide +kernel
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 103972577
noncomputable def c491tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c33ff03033f3000c3c300cc3cf0
noncomputable def c491tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30200f8cfd30c4f3103c4ffd
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c491t⟩
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tl.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 1) c491tr.values = true := by
  decide +kernel
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 167972577
noncomputable def c492tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff03033cf00fc0ff03cc3f3000c0c30f0c0cf0
noncomputable def c492tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7fcc00c4c31f3303cc3c33f0c3330fcc
noncomputable def c492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c492tll c492tlr
noncomputable def c492trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4ff1ffc40fd33c7cf13cc7f3103c43f1
noncomputable def c492trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33e3cfbf3e00f8c3e3ff7ffd0c0bc3e
noncomputable def c492tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c492trl c492trr
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c492t⟩
theorem c492tll_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tll.values = true := by
  decide +kernel
theorem c492tlr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tlr.values = true := by
  decide +kernel
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c492tll c492tlr (by decide +kernel) c492tll_closed c492tlr_closed
theorem c492trl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492trl.values = true := by
  decide +kernel
theorem c492trr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492trr.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c492trl c492trr (by decide +kernel) c492trl_closed c492trr_closed
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 231972577
noncomputable def c493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c0c3c33cf000c3c30fcc3ff0
noncomputable def c493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30200f8ffd3cc40f133f4002
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c493t⟩
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tl.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 1) c493tr.values = true := by
  decide +kernel
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 1) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 423972577
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30200f8cfd3cc40f13ff43cc3030f0cf3c0030f0c3f30ffc0c31
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 487972577
noncomputable def c495tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0303f0ffc0c0c3cc3f3000c0c30f0c3cf0
noncomputable def c495tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31ff3003130c43ccfc30cccf330fcc
noncomputable def c495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c495tll c495tlr
noncomputable def c495trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7ff103f4cfdf3c43f1fcc40f133c4ff1
noncomputable def c495trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf8f3efcf8c3efff430200fbc3e
noncomputable def c495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c495trl c495trr
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c495t⟩
theorem c495tll_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tll.values = true := by
  decide +kernel
theorem c495tlr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tlr.values = true := by
  decide +kernel
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c495tll c495tlr (by decide +kernel) c495tll_closed c495tlr_closed
theorem c495trl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495trl.values = true := by
  decide +kernel
theorem c495trr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495trr.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c495trl c495trr (by decide +kernel) c495trl_closed c495trr_closed
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 551972577
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30c0c3c33cf000c3c30fcc3ff0
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc30200f8ffd3cc40f133f4002
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 615972577
noncomputable def c497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc30200f8cfd3cc40f13ff43cc3030f0cf3c0030f0c3f30ffc0c31
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  decide +kernel
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 743972577
noncomputable def c498tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0303f0ffc0c0c3cc3f3000c0c30f0c3cf0
noncomputable def c498tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf31ff30c31f0c43ccfc30cccf330fcc
noncomputable def c498tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c498tll c498tlr
noncomputable def c498trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdffc40fd33f43f103c4cf1f3c4ff1
noncomputable def c498trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330cf8f3efcf8c3efff430200fbc3e
noncomputable def c498tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c498trl c498trr
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c498t⟩
theorem c498tll_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tll.values = true := by
  decide +kernel
theorem c498tlr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tlr.values = true := by
  decide +kernel
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c498tll c498tlr (by decide +kernel) c498tll_closed c498tlr_closed
theorem c498trl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498trl.values = true := by
  decide +kernel
theorem c498trr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498trr.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c498trl c498trr (by decide +kernel) c498trl_closed c498trr_closed
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 807972577
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc30200f8cfd3cc40f13ff43cc3030f0cf3c0030f0c3f30ffc0c31
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 1063972577
noncomputable def c500tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0cffc0c0cf0300f000c3c30fcc3cf0
noncomputable def c500tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c31f0c4fcc3333ccc0f33fcc
noncomputable def c500tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c500tll c500tlr
noncomputable def c500trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdffc4cfdf3f43f103c4cf1f3c4ff1
noncomputable def c500trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf3efcfbc3e0c0803e30f833e
noncomputable def c500tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c500trl c500trr
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c500t⟩
theorem c500tll_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tll.values = true := by
  decide +kernel
theorem c500tlr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tlr.values = true := by
  decide +kernel
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c500tll c500tlr (by decide +kernel) c500tll_closed c500tlr_closed
theorem c500trl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500trl.values = true := by
  decide +kernel
theorem c500trr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500trr.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c500trl c500trr (by decide +kernel) c500trl_closed c500trr_closed
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 1127972577
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc30200f8cfd3cc40f13ff43cc3030f0cf3c0030f0c3f30ffc0c31
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 1191972577
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc313030f0c0f33cf000c3c30fcc3ff0
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccc03e00cc30203c4cfd3ff40c2
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 1255972577
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc313030f0c0f33cf000c3c30fcc3ff0
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc03303cc30203c4cfd3ff403e
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 232772577
noncomputable def c504tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f33ccc0f333ccf0300cc00c3c3030330cc
noncomputable def c504tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3df3c4ff1ffc70f130c7c3103c4cf1
noncomputable def c504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c504tll c504tlr
noncomputable def c504trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f803ec0f8c3eccc8f32f3f4ffd0ccbf32
noncomputable def c504trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3330fcc33f0f0feccf8f3efcfb3fe
noncomputable def c504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c504trl c504trr
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c504t⟩
theorem c504tll_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tll.values = true := by
  decide +kernel
theorem c504tlr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tlr.values = true := by
  decide +kernel
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c504tll c504tlr (by decide +kernel) c504tll_closed c504tlr_closed
theorem c504trl_closed : every (GhostNGram.checkLocal c504M c504S 1) c504trl.values = true := by
  decide +kernel
theorem c504trr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504trr.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 1) c504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c504trl c504trr (by decide +kernel) c504trl_closed c504trr_closed
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 872772577
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff133c7cf1f0c7fcc30c40f10f30cccf330c0c00c3c30f030fcc
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3fff8cf3fcf833e3cfbcfe30f833200fbcfdf0f4cfdfff7c3e
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 105572577
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0c0030c0c0c33cf000c3c30fcc3ff0
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc300c833200f8cfd30c4f3103c4ffd
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part148
