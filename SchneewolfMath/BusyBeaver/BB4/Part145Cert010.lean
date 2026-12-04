import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c575M : Machine 4 := unpackMachine4 771988477
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33ce00cc00e33f70020f38c3103c4c0c00c3c3003330f1
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 778388477
noncomputable def c576t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf38033033b00200383ce33f40f1c3c4c0c00c3c3030c4002
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c576t⟩
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  decide +kernel
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 794388477
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30020c08c3d33f4ffd30c40f100c3c3030330f1
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f30f3b3ce3c080cec338033
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 807188477
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe00cccfdc0083fe30c40f100c3c3030330f1
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 810388477
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3002c3c4cfdf3f4c3100c3c3030300f1
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30333ffbffe00cc3fef0f8cfef3fb3fe
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 823188477
noncomputable def c580tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3ccfc33033ccccf33f00c000c0f0300c030f0cc
noncomputable def c580tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f10cfc733f13cfc4f0f10c0c400f1c03c7f0f1
noncomputable def c580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c580tll c580tlr
noncomputable def c580trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fd3ffc7fff10c3f43ff1c3fc4cff1f3fc73ff1
noncomputable def c580trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30033c0ff8c3fef0ffbc0fef000bc03e303f803fe
noncomputable def c580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c580trl c580trr
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c580t⟩
theorem c580tll_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tll.values = true := by
  decide +kernel
theorem c580tlr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tlr.values = true := by
  decide +kernel
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c580tll c580tlr (by decide +kernel) c580tll_closed c580tlr_closed
theorem c580trl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580trl.values = true := by
  decide +kernel
theorem c580trr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580trr.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c580trl c580trr (by decide +kernel) c580trl_closed c580trr_closed
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 5888796477
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c00fc008033033c0f1c3c4c0c00c3c3030c4cfd
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 8448796477
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x578e365542bde38d9551ef7800c5542bde01c9551ef78072554000a00014300550e36a9800000000600c928000180c24a0000600af7800c554
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5192000e255464800028156120000a0400000032817bd401cab80af50e36ae02bd40032b81ef5000cae02bd401cab81ef50e36ae0
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128036980052) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7bdf1b55ea4002c6d57a9015f1b55ea4af7c6d57a9015e3955ea4af78e557a9015e0655ea4af781957a97bde0655ea5ef78e557a9
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7ab0000e51deac000060f2a8c01c6c9deac0071b277bd401c7168aa300004837bd400030c9ef50003c4a2bd401c7169eac0000483
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22817014530) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1478676723861) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x71b007200e200300018000), (unpackWindows 12 3 5 0x7ab0f7bcaf780af7bd457a80552b09519255180028000), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128036980052) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22817014530) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1478676723861) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 11008796477
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30020c08c3d33f4ffd30c40f100c3c3030330f1
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfc3cc3f33c0803303cf3f3
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 18688796477
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c303033c31
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff00cfc33f0ffcff
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 23808796477
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffc033cf08fc203ff002c3c4cfd30c4030f0c0c0c03c43c2
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 1027844477
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c00b00e3fc43f1cfc7ff103c4cccf3330f000c00f030330f1
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 1031052477
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4cccf330031c3c000c00c0c3003c0c0c
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc002c00b00effc40cd0fc73f13fc70cd
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 1031060477
noncomputable def c588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ccc00c40f1c3c0c0c00c0c3003c0ccc
noncomputable def c588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c337002c03800dcfc4ff1ffc40cd
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c588t⟩
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  decide +kernel
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 1031068477
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ccc00c40f1c3c0c0c00c0c3003c0ccc
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00800ec0380cdcfc4ff1ffc70cd
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 1031100477
noncomputable def c590tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c0ccf0f33c0f0f00c3c330f0fc3c0c0f00fcc33f300f0c000300c0c33030cf0c3c0f0
noncomputable def c590tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3303c0c0c333fff0cffc0fff00c033cff0fcfc0cff0ccfc0fcf0ff3c033f03cfc03ff0
noncomputable def c590tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c590tlll c590tllr
noncomputable def c590tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330c40c31c30c4c031000c70031f00c4ffccfcf303fcc0cf303ccc3f333fccc3cf33ffcc
noncomputable def c590tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c7ff31003c43f3133cc7cf313fcc40f313ccc7f331f0cc40331c0cc4c3310ccc70f31
noncomputable def c590tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248881) c590tlrl c590tlrr
noncomputable def c590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c590tll c590tlr
noncomputable def c590trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0370c0d0f037f00d0c034f00d03034000d3ffc7fff1c3fc433f13cfc7f3f10ffc7000d
noncomputable def c590trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f3403cdc0f34cccd033370ccdf3334c0cd0033700cd3fc340f0dc3c343f0dffc37c0cd
noncomputable def c590trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261133) c590trll c590trlr
noncomputable def c590trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33038c00ef0038cc02fff34c00233c083fcd33f37cfcd03f3433cd3cf37f3cdc3f34ffcd
noncomputable def c590trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ff3c3ccf03f3c00cccfcef3f3b0c3330f38cccef3338c0ce33c3bcf0ef033bc3ce
noncomputable def c590trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248846) c590trrl c590trrr
noncomputable def c590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c590trl c590trr
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197617) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 7 3 2 0x3f3c3f0cc00), c590t⟩
theorem c590tlll_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlll.values = true := by
  decide +kernel
theorem c590tllr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tllr.values = true := by
  decide +kernel
theorem c590tll_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c590tlll c590tllr (by decide +kernel) c590tlll_closed c590tllr_closed
theorem c590tlrl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlrl.values = true := by
  decide +kernel
theorem c590tlrr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlrr.values = true := by
  decide +kernel
theorem c590tlr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248881) c590tlrl c590tlrr (by decide +kernel) c590tlrl_closed c590tlrr_closed
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c590tll c590tlr (by decide +kernel) c590tll_closed c590tlr_closed
theorem c590trll_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trll.values = true := by
  decide +kernel
theorem c590trlr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trlr.values = true := by
  decide +kernel
theorem c590trl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261133) c590trll c590trlr (by decide +kernel) c590trll_closed c590trlr_closed
theorem c590trrl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trrl.values = true := by
  decide +kernel
theorem c590trrr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trrr.values = true := by
  decide +kernel
theorem c590trr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248846) c590trrl c590trrr (by decide +kernel) c590trrl_closed c590trrr_closed
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c590trl c590trr (by decide +kernel) c590trl_closed c590trr_closed
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 2) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197617) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 1031108477
noncomputable def c591tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcccf330ff0ffc0c0cc3c03f000c0c3003c33f0
noncomputable def c591tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x334ff1ffc400dc3c43f1ff3003103c73f1
noncomputable def c591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c591tll c591tlr
noncomputable def c591trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f02c038302cc08f02ff340020f373cd3f37002
noncomputable def c591trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3c33b3cecc38f0efc38033
noncomputable def c591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c591trl c591trr
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c591t⟩
theorem c591tll_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tll.values = true := by
  decide +kernel
theorem c591tlr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tlr.values = true := by
  decide +kernel
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c591tll c591tlr (by decide +kernel) c591tll_closed c591tlr_closed
theorem c591trl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591trl.values = true := by
  decide +kernel
theorem c591trr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591trr.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c591trl c591trr (by decide +kernel) c591trl_closed c591trr_closed
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 1031132477
noncomputable def c592tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13333ccc00c70f000c0c3003c0c0c
noncomputable def c592tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3f7002c03bff10fc73f13fc40fd
noncomputable def c592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c592tl c592tr
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c592t⟩
theorem c592tl_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tl.values = true := by
  decide +kernel
theorem c592tr_closed : every (GhostNGram.checkLocal c592M c592S 1) c592tr.values = true := by
  decide +kernel
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c592tl c592tr (by decide +kernel) c592tl_closed c592tr_closed
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 1031140477
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1f330031f0c70f03033c3000c0c3003c0ccc
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03803333f7cfdc00bc3d03f7ff1cfc4ff130f70fd
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 1031148477
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc00c7031c3c0c0c00c0c3003c0ccc
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf002c038c0effc40fd0fc73f13fc70fd
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 1031172477
noncomputable def c595tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ccfc0ff0ffc30f000c0c3003c03f0
noncomputable def c595tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c403103c4fccf3303cccf33fcc
noncomputable def c595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c595tll c595tlr
noncomputable def c595trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff403dcfc4ff1ffc40fd
noncomputable def c595trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3cecf380cefff7002c03b0ce
noncomputable def c595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c595trl c595trr
noncomputable def c595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c595tl c595tr
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c595t⟩
theorem c595tll_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tll.values = true := by
  decide +kernel
theorem c595tlr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tlr.values = true := by
  decide +kernel
theorem c595tl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c595tll c595tlr (by decide +kernel) c595tll_closed c595tlr_closed
theorem c595trl_closed : every (GhostNGram.checkLocal c595M c595S 1) c595trl.values = true := by
  decide +kernel
theorem c595trr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595trr.values = true := by
  decide +kernel
theorem c595tr_closed : every (GhostNGram.checkLocal c595M c595S 1) c595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c595trl c595trr (by decide +kernel) c595trl_closed c595trr_closed
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c595tl c595tr (by decide +kernel) c595tl_closed c595tr_closed
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 1031180477
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13333ccc00c70f000c0c3003c0c0c
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3f7002c03bff10fc73f13fc40fd
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 1034244477
noncomputable def c597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf002c03bff1cfc4ff1000b0f1f3300f1303003003c30f033303f1
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c597t⟩
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  decide +kernel
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 1037444477
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c00b00e3fc43f1cfc7ff103c4cccf3330f000c00f030330f1
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 1043852477
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f13030cccf3330f00033c3000c0c3003c300c
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00cfccd000b00203370cdcfc4ff1ffc4ccd
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 1043860477
noncomputable def c600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f1f33003103c70f03033c3000c0c3003c0ccc
noncomputable def c600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00ccccdf337002c0340cd3fc7ff100370cd
noncomputable def c600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c600tl c600tr
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c600t⟩
theorem c600tl_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tl.values = true := by
  decide +kernel
theorem c600tr_closed : every (GhostNGram.checkLocal c600M c600S 1) c600tr.values = true := by
  decide +kernel
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c600tl c600tr (by decide +kernel) c600tl_closed c600tr_closed
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 1043868477
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f133c7cccf030ccc03c40f0c3c0c3000c3030f0c0c0c
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc038033f33700200380cdc334ff10fc73f1ffc4ccd
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 1043900477
noncomputable def c602tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f00cfc0ccf0303c030f00f3c0f3300fcc0fc30000c0f0300ccc0ff30
noncomputable def c602tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c433f1030c4033103cc4fccc3cf303c0c0ffc0300c3c330ffcc
noncomputable def c602tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c602tll c602tlr
noncomputable def c602trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc0ef0c38cf0233008c302f003803cd03f340ccd00c3430cd0f334c002
noncomputable def c602trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fcf0ff3c3ccf00f3c33cf0033c30cfc3cef033bcccef3f3b0333
noncomputable def c602tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249614) c602trl c602trr
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c602t⟩
theorem c602tll_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tll.values = true := by
  decide +kernel
theorem c602tlr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tlr.values = true := by
  decide +kernel
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c602tll c602tlr (by decide +kernel) c602tll_closed c602tlr_closed
theorem c602trl_closed : every (GhostNGram.checkLocal c602M c602S 2) c602trl.values = true := by
  decide +kernel
theorem c602trr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602trr.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 2) c602tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249614) c602trl c602trr (by decide +kernel) c602trl_closed c602trr_closed
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 2) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 1043908477
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc400f10cfc4fccc0f030f0cc3cf30c3f0303c0ccf03f0c000303c0c00c303ccc0300c
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf3c0ccf00f3c00cfc0cef333b0c3300c3bc00ef3038cc020f334c00230c0bc30e
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 2) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 2) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 1043932477
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c7c0c3333ccc03c30f000c0c30f0c0c0c
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfdc00b00e03f70fdcfc4ff1ffc4cfd
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 1043940477
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f1f333c3103c70f03033c3000c0c3003c0ccc
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e00cccfdf3f7002f0f40fd3fc7ff130f70fd
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 1043948477
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c4ccc3033c0cf3330f00033c3000c0c3003c300c
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0e00cf00e000b002303b0fd33f7ff1cfc4ff103f7cfd
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 1043980477
noncomputable def c607tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f00c030f330303c0ccf00f0c0fc30000c030303c0c03330
noncomputable def c607tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff10ffc400f100fc433f13f33033cc0c330f0cc0f330f3cc
noncomputable def c607tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c607tll c607tlr
noncomputable def c607trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc0ef3038c3023003bc00e00ff4c0020c3f40cfd0f3f4cc02
noncomputable def c607trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33cf0c33c0ccf00f33333bcccef0c38c0cef033b0033
noncomputable def c607tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c607trl c607trr
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 4 3 2 0x3c3300), c607t⟩
theorem c607tll_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tll.values = true := by
  decide +kernel
theorem c607tlr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tlr.values = true := by
  decide +kernel
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c607tll c607tlr (by decide +kernel) c607tll_closed c607tlr_closed
theorem c607trl_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trl.values = true := by
  decide +kernel
theorem c607trr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607trr.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 2) c607tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c607trl c607trr (by decide +kernel) c607trl_closed c607trr_closed
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 2) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 1047052477
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c4cccf330c31c3c300c00c3c3003c0c0c
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc002c00b00effc4ccd0fc73f13fc7ccd
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 1047060477
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c4c31f330031f0c70f03033c3000c0c3003c0ccc
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0380333337ccdc00b00d0337ff1cfc4ff100370cd
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 1047068477
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc30c7c31c3c0c0c00c3c3003c0ccc
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f337002c03bff10fc73f13fc4ccd
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 1047100477
noncomputable def c611tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfc0c3f00cfc03cf0fc3c0ccf0ff3c0c0f0fccc3ff300f0c000300c0c3f030ff0c030f0
noncomputable def c611tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff313ccc40f313f0c400313c0c403313cf30f0cc3f330300c0ffc3fff00f030ffcc
noncomputable def c611tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c611tll c611tlr
noncomputable def c611trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c08cc0230c08ffcd3cf340fcd30008fccd00334f0cd0cc3433f10ffc40c0d0fc3403cd
noncomputable def c611trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ff3c33cf03f3c3ccf0c33c0ccf00f3f3f3bcccef0f3bcf0ef303bc30ef033b0033
noncomputable def c611tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245774) c611trl c611trr
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c611t⟩
theorem c611tll_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tll.values = true := by
  decide +kernel
theorem c611tlr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tlr.values = true := by
  decide +kernel
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c611tll c611tlr (by decide +kernel) c611tll_closed c611tlr_closed
theorem c611trl_closed : every (GhostNGram.checkLocal c611M c611S 2) c611trl.values = true := by
  decide +kernel
theorem c611trr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611trr.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 2) c611tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245774) c611trl c611trr (by decide +kernel) c611trl_closed c611trr_closed
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 2) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 1047108477
noncomputable def c612tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc000f0fccc03f303fcc3fc300ccc3f030000c0f0303f0c0f330
noncomputable def c612tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcff03ffc0c3f03cfc3f3f03f3c3fcf03c3c3f0f0333c003f0
noncomputable def c612tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49392) c612tlll c612tllr
noncomputable def c612tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffcc0c0c433cc3cf303fcc3c3303ccc0c0303c0c0c330fccc
noncomputable def c612tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f103fc4ff31003c403f10ccc4f331030c43c313f0c43f31
noncomputable def c612tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c612tlrl c612tlrr
noncomputable def c612tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c612tll c612tlr
noncomputable def c612trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x8c0023cf343fcd3ff343ccd3f334f0cd0303430cd0333433cd
noncomputable def c612trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c30e0cc3bcc0e00c38c30e3003bc00e00c08c30233c08cc0e
noncomputable def c612trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52226) c612trll c612trlr
noncomputable def c612trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfcef3f3bccce30f3bc3ce3033bc0ce33c3bcf0e0fc38ccce
noncomputable def c612trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f3c3fcf00f3033cf0cf3c0ccf0f33c00cc0c33c30cc00f3
noncomputable def c612trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c612trrl c612trrr
noncomputable def c612tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c612trl c612trr
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c612t⟩
theorem c612tlll_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tlll.values = true := by
  decide +kernel
theorem c612tllr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tllr.values = true := by
  decide +kernel
theorem c612tll_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49392) c612tlll c612tllr (by decide +kernel) c612tlll_closed c612tllr_closed
theorem c612tlrl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tlrl.values = true := by
  decide +kernel
theorem c612tlrr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tlrr.values = true := by
  decide +kernel
theorem c612tlr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c612tlrl c612tlrr (by decide +kernel) c612tlrl_closed c612tlrr_closed
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c612tll c612tlr (by decide +kernel) c612tll_closed c612tlr_closed
theorem c612trll_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trll.values = true := by
  decide +kernel
theorem c612trlr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trlr.values = true := by
  decide +kernel
theorem c612trl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52226) c612trll c612trlr (by decide +kernel) c612trll_closed c612trlr_closed
theorem c612trrl_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trrl.values = true := by
  decide +kernel
theorem c612trrr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trrr.values = true := by
  decide +kernel
theorem c612trr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c612trrl c612trrr (by decide +kernel) c612trrl_closed c612trrr_closed
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 2) c612tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c612trl c612trr (by decide +kernel) c612trl_closed c612trr_closed
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 2) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 1047132477
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c4cccf330c31c3c0c0c00c3c3003c3c0c
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfdc00b00e3fc7ff1c3c43f1cfc4cfd
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 1047140477
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc30c7c31c3c0c0c00c3c3003c0ccc
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfdc00b00effc7c3d0fc73f13fc4cfd
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 1047172477
noncomputable def c615tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc03f0cfc0ff0c3c0cf000c3c3003c3cf0
noncomputable def c615tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc4c31f0c4331cf30fcc3333ccc0f33fcc
noncomputable def c615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c615tll c615tlr
noncomputable def c615trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7ff133f7cfd0fc73f1fcc40f1c3c4ff1
noncomputable def c615trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c3383cecf3b00e3ff7ffdc0080ce
noncomputable def c615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c615trl c615trr
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c615t⟩
theorem c615tll_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tll.values = true := by
  decide +kernel
theorem c615tlr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tlr.values = true := by
  decide +kernel
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c615tll c615tlr (by decide +kernel) c615tll_closed c615tlr_closed
theorem c615trl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615trl.values = true := by
  decide +kernel
theorem c615trr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615trr.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c615trl c615trr (by decide +kernel) c615trl_closed c615trr_closed
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 1047180477
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c4f31fcc4c313f33fccf0c4cccffc0c0cc3c0030f0c00f0f3c3ccc
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c33b3cec008ffdfff700e0ff4cfdf3f4ff10fc73f1ffc73fd
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 1050252477
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f103c4cccf3330f10333cf030330f000c00f033c30cc
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33c0cc00e300bc02c03bfcd000b3cdffc43cd3f37002
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 1050260477
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f103c7ccc00c70f13030cf0f3c00f000c0c30c3c0ccc
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf033f00b002300b00e3f343cdcf340cdffc400dc337fcd
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 1050268477
noncomputable def c619tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c619tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf373f13fc7ff103c70f1f330fccff303f1
noncomputable def c619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c619tll c619tlr
noncomputable def c619trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03b3023c0bf02300bc023f37fcdc008302
noncomputable def c619trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f303cf0f30fcc033c3383cecf3b033
noncomputable def c619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c619trl c619trr
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c619t⟩
theorem c619tll_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tll.values = true := by
  decide +kernel
theorem c619tlr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tlr.values = true := by
  decide +kernel
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c619tll c619tlr (by decide +kernel) c619tll_closed c619tlr_closed
theorem c619trl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619trl.values = true := by
  decide +kernel
theorem c619trr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619trr.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c619trl c619trr (by decide +kernel) c619trl_closed c619trr_closed
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 1050300477
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf31030c403313c3303ff00c030fccc3f3c0f0f00f3c0c0f0000c03f300c3c033f0
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf00cfcf33f3c38fc02f003b00333000833cd03f340ccd0cfc40f0d00f34f002
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 1050308477
noncomputable def c621tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cc3c3303ff00cfc00ff00c0300cf00f3c030f0000c0c0f03c3c0fcf0
noncomputable def c621tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30023c0080fcd00f3433cd3000803f10cfc43fcc3f33033cc003c40ff1
noncomputable def c621tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15564) c621tll c621tlr
noncomputable def c621trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccce30f3bcf0e03c38cf0e303383f023003833020f008fc0203c0bc00e
noncomputable def c621trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcccff3333cc03f330fcccf33f3ccfc033c00ccc03303cccc0f3
noncomputable def c621tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c621trl c621trr
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c621t⟩
theorem c621tll_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tll.values = true := by
  decide +kernel
theorem c621tlr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tlr.values = true := by
  decide +kernel
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15564) c621tll c621tlr (by decide +kernel) c621tll_closed c621tlr_closed
theorem c621trl_closed : every (GhostNGram.checkLocal c621M c621S 2) c621trl.values = true := by
  decide +kernel
theorem c621trr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621trr.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 2) c621tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c621trl c621trr (by decide +kernel) c621trl_closed c621trr_closed
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 2) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 1050332477
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1f3300f1c3c7cf030330f000c00f033c0ccc
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c0ccc02f00b00e3ff7ffdffc43fdcff7002
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 1) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 1050340477
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f103c7cccf0c70f13030cf0f3c00f000c3c30c3c0ccc
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf033f00b002300b00e3ff43fdcff4cfdffc7c3df3f7ffd
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 1050348477
noncomputable def c624tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fc0ccf00f3c0fcf00c3c0f0f0000c000f0303c00cf0
noncomputable def c624tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff303ccc3f330f3cc0f03030cc33fc0fff00c030f0cc
noncomputable def c624tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c624tlll c624tllr
noncomputable def c624tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c008000230008300200ff433fd00fc433f10ffc43ffd
noncomputable def c624tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3038ff023003bc00e30c08f302330083c023f008cf02
noncomputable def c624tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c624tlrl c624tlrr
noncomputable def c624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c624tll c624tlr
noncomputable def c624trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33bcf0e0fc3bc0cef0c38330ef3038030e30c38cf0e
noncomputable def c624trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300ccffce000cf0033f0f38f3cef33383cce3f33bcfce
noncomputable def c624trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c624trll c624trlr
noncomputable def c624trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cccc333f0ccc0f33f30cc0333030cf0c33330cf0333
noncomputable def c624trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff3c0fcfc3f3c3fcf0cf3f3ccf00f3f03cfccf3
noncomputable def c624trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53043) c624trrl c624trrr
noncomputable def c624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245811) c624trl c624trr
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52238) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c624t⟩
theorem c624tlll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlll.values = true := by
  decide +kernel
theorem c624tllr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tllr.values = true := by
  decide +kernel
theorem c624tll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c624tlll c624tllr (by decide +kernel) c624tlll_closed c624tllr_closed
theorem c624tlrl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlrl.values = true := by
  decide +kernel
theorem c624tlrr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlrr.values = true := by
  decide +kernel
theorem c624tlr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c624tlrl c624tlrr (by decide +kernel) c624tlrl_closed c624tlrr_closed
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c624tll c624tlr (by decide +kernel) c624tll_closed c624tlr_closed
theorem c624trll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trll.values = true := by
  decide +kernel
theorem c624trlr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trlr.values = true := by
  decide +kernel
theorem c624trl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c624trll c624trlr (by decide +kernel) c624trll_closed c624trlr_closed
theorem c624trrl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trrl.values = true := by
  decide +kernel
theorem c624trrr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trrr.values = true := by
  decide +kernel
theorem c624trr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53043) c624trrl c624trrr (by decide +kernel) c624trrl_closed c624trrr_closed
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245811) c624trl c624trr (by decide +kernel) c624trl_closed c624trr_closed
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52238) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 1050372477
noncomputable def c625tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0c33333f03fc3ff033c3cf000c00f0c3c03f0
noncomputable def c625tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc43f1cfc4ff1ff300f10f333cc3f330f1
noncomputable def c625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15564) c625tll c625tlr
noncomputable def c625trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc08302cc08f02c008c02cff4ffdfff7c02
noncomputable def c625trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3cf38033033b0ce0f3b033
noncomputable def c625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c625trl c625trr
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c625t⟩
theorem c625tll_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tll.values = true := by
  decide +kernel
theorem c625tlr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tlr.values = true := by
  decide +kernel
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15564) c625tll c625tlr (by decide +kernel) c625tll_closed c625tlr_closed
theorem c625trl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625trl.values = true := by
  decide +kernel
theorem c625trr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625trr.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c625trl c625trr (by decide +kernel) c625trl_closed c625trr_closed
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 1050380477
noncomputable def c626tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3030ff0ffc0cf000c00f0c3c3cf0
noncomputable def c626tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc43f1cfc40f1f330fccff330f1
noncomputable def c626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c626tll c626tlr
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcf033c3cf3cec03b0ce00ccf02300bc02fff43fdcff4ffdc00bf02
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c626t⟩
theorem c626tll_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tll.values = true := by
  decide +kernel
theorem c626tlr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tlr.values = true := by
  decide +kernel
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c626tll c626tlr (by decide +kernel) c626tll_closed c626tlr_closed
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 1) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 1053444477
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f10c330f0cc003c4300c000c000f0303c000cc
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cf00330c0cfc00e30008000e300380033
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 1059852477
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4cccf3300f1c3c000c00c0c3003c0c0c
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33000b002c0f80cdcfc4ff1ffc70cd
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 1) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 1059860477
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7ccc00c40f1c3c0c0c00c0c3003c0ccc
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c337002c0f800dcfc4ff1ffc40cd
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 1059868477
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c70f000c0c3003c0c0c
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c00803ec0f80cdcfc4ff1ffc70cd
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 1059900477
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x39ce2810000e8b8a04ad680038d0000b18c62e0056800954c0000000ca04002c5ce8b8000ae7462e0002800050c00000000601aab800018001540026660002ba318b8
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2b540002e98aa30000483015a01c5cd4ad50003a5d01540000c0800281336a9015a01d1aa40003a3171500011739c5400039d1715000118c5c540028e2e735
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73589377) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x46317462e7440388e2e8b9c00240018000), (unpackWindows 5 3 5 0xad2b5402a80028000), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 2) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73589377) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 1059908477
noncomputable def c632tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff030303f0cfc0ff0c3c0cf000c0c3003c3cf0
noncomputable def c632tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3373f13fc7ff103c70f1f330fccff303f1
noncomputable def c632tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c632tll c632tlr
noncomputable def c632trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fb3023c0bf02ff370020f373cd3f34302
noncomputable def c632trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcc0f3c3cc3f3c3fb3feccf8f3efcf8033
noncomputable def c632tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c632trl c632trr
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c632t⟩
theorem c632tll_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tll.values = true := by
  decide +kernel
theorem c632tlr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tlr.values = true := by
  decide +kernel
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c632tll c632tlr (by decide +kernel) c632tll_closed c632tlr_closed
theorem c632trl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trl.values = true := by
  decide +kernel
theorem c632trr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632trr.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c632trl c632trr (by decide +kernel) c632trl_closed c632trr_closed
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 1059916477
noncomputable def c633tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc03ff00f3c33cf00cfc030f0cc3c0c0f0000c33030f03c00cf0
noncomputable def c633tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc4f3f1ff33000f100fc40ccc0f330f0cc0c03030ccfc330fccc
noncomputable def c633tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c633tll c633tlr
noncomputable def c633trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf00f8033ef3f34c002300fbc3cd03f3403cd30337c0cd30f34cfcd
noncomputable def c633trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccfff33fcccc0f330fccf00330cccccf3ef0cf80f3ef3cf8f333
noncomputable def c633tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49982) c633trl c633trr
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 6 3 2 0xfcf0fc300), c633t⟩
theorem c633tll_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tll.values = true := by
  decide +kernel
theorem c633tlr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tlr.values = true := by
  decide +kernel
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c633tll c633tlr (by decide +kernel) c633tll_closed c633tlr_closed
theorem c633trl_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trl.values = true := by
  decide +kernel
theorem c633trr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633trr.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 2) c633tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49982) c633trl c633trr (by decide +kernel) c633trl_closed c633trr_closed
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 2) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 1059932477
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c70f000c0c3003c0c0c
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf002c0f80fdcfc4ff1ffc70fd
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 1059940477
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c43f1f333c3103c70f03033c3000c0c3003c0ccc
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e00cccfdf3f7002f0f40fd3fc7ff130f70fd
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 1059948477
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc4cccf3300f103c30f000c0c30f0c0c0c
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e00cf002c0f8c3ec3f4cfd3fc7ff103f7cfd
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 1059972477
noncomputable def c637tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc33f03fc30f000c0c3003c03f0
noncomputable def c637tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c73cc3333ccc0f30fcc
noncomputable def c637tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c637tll c637tlr
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3fecff80fec00b03ec3f8ffd0ff73fd03f73f13fc7ff1c3f7ffd
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c637t⟩
theorem c637tll_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tll.values = true := by
  decide +kernel
theorem c637tlr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tlr.values = true := by
  decide +kernel
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c637tll c637tlr (by decide +kernel) c637tll_closed c637tlr_closed
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 1) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 1059980477
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13333ccc03c70f000c0c3003c0c0c
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf002c0f80fdcfc4ff1ffc70fd
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 1059996477
noncomputable def c639tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cc0c33330cc3c333c0f0000c33030303c0300c
noncomputable def c639tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4ffccfff303fccc3f30cfccf3f333fcc
noncomputable def c639tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4044) c639tll c639tlr
noncomputable def c639trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c03ef03f4c002300fbf3f10cfc733f13cfc4c0fd
noncomputable def c639trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfcf33f33cfcf0033c0ff8c3fef0ff833f3
noncomputable def c639tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c639trl c639trr
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c639t⟩
theorem c639tll_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tll.values = true := by
  decide +kernel
theorem c639tlr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tlr.values = true := by
  decide +kernel
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4044) c639tll c639tlr (by decide +kernel) c639tll_closed c639tlr_closed
theorem c639trl_closed : every (GhostNGram.checkLocal c639M c639S 2) c639trl.values = true := by
  decide +kernel
theorem c639trr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639trr.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 2) c639tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c639trl c639trr (by decide +kernel) c639trl_closed c639trr_closed
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 2) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 1063052477
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4cccf330c31c3c300c00c3c3003c0c0c
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc002c00b03effc4ccd0fc73f13fc7ccd
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 1063060477
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c70f1f33003130c70f03033c3000c0c3003c0ccc
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f80333337ccdc00b00d0337ff1cfc4ff100370cd
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 1063068477
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13333ccc30c70f000c3c3003c0c0c
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f337002c0fbff10fc73f13fc4ccd
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 1063100477
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xca0400039ce2812b5a01ba340002c6318b8015a0025531aab8000281000ae7462e0002c5ce8b8000a37462e0002800050c00000000601572800018001540026660002ba318b8
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2b540002e98aa300004832b5401ba974002ba2e735015a3745cd40550000302000a04cdaa40003a31715000118c5c5400045ce715000118b8a05aab80037150000e745c540568dd46a9
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61006465) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2318ba3173a23745d1745ce00dc00240018000), (unpackWindows 6 3 5 0x1aab80ad2b5402a80028000), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 2) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 2) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61006465) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 1063108477
noncomputable def c644tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c40f1f330c31c3c4c0cf0300f000c3c30c3c0ccc
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf80330cfb33e3cfbccdc00bff1cfc4ff1333703e
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c644t⟩
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tl.values = true := by
  decide +kernel
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 1) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 1063132477
noncomputable def c645tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4cccf330c31c3c0c0c00c3c3003c3c0c
noncomputable def c645tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f7002c0fbff10fc73f13fc4cfd
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c645t⟩
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  decide +kernel
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 1063140477
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc30c7c31c3c0c0c00c3c3003c0ccc
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfcfdc00b03effc7c3d0fc73f13fc4cfd
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 1063148477
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c7ccc30c7c31c3c0c0c00c3c3003c0ccc
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf002c0fbc3effc4cfd0fc73f13fc7cfd
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 1063172477
noncomputable def c648tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff30c31cf33ccc0f30fccc330c0c03300f000c3c30c3c0ccc
noncomputable def c648tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f8033c0fb00200f80fe33f7ff130f73f1c3c43f13fc7cfd
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c648t⟩
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  decide +kernel
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 1063180477
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c7fcc30c70f1f330c0c33300f000c3c30c3c0fcc
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff8033c0fbffdc00b0fecff7cfd0ff70fd30f40fd33f4ffd
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 1063188477
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10fc7ccc30c40f1c3c0c0c00c3c3003c0ccc
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe00cc3fecff8ffef3f70023fc7ff133f703e
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
