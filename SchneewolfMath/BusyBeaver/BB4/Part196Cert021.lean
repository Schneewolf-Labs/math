import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c1826M : Machine 4 := unpackMachine4 5528695217
noncomputable def c1826tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f2033340cf2033c400f10c3c43cf10fcc0333033cc00330000c0c03030cc00f31
noncomputable def c1826tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33c3ccf33c3cc30f0cc3c3f0f30f0cccc3c0f0cc0c3c000f00c3c330cc00f
noncomputable def c1826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1826tl c1826tr
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1826t⟩
theorem c1826tl_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tl.values = true := by
  decide +kernel
theorem c1826tr_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826tr.values = true := by
  decide +kernel
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1826tl c1826tr (by decide +kernel) c1826tl_closed c1826tr_closed
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 5528719217
noncomputable def c1827tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc0333033cc0cc30000c0c030030c0c330
noncomputable def c1827tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc000c03f200f380ccd003c430f10f3c40cf2
noncomputable def c1827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1827tll c1827tlr
noncomputable def c1827trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f0f0cc33330f00c300c0f0303c3c0cc0c3
noncomputable def c1827trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3f0f0c33c330f3003ccc0f30c3ccf0f
noncomputable def c1827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50115) c1827trl c1827trr
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199683) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1827t⟩
theorem c1827tll_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tll.values = true := by
  decide +kernel
theorem c1827tlr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tlr.values = true := by
  decide +kernel
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1827tll c1827tlr (by decide +kernel) c1827tll_closed c1827tlr_closed
theorem c1827trl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827trl.values = true := by
  decide +kernel
theorem c1827trr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827trr.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50115) c1827trl c1827trr (by decide +kernel) c1827trl_closed c1827trr_closed
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199683) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 5528759217
noncomputable def c1828t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf3003c3f0fc000c03f200f38c3c3033f400f10c3c43f30000c0c03003cc40cf2
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c1828t⟩
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828t.values = true := by
  decide +kernel
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 5528775217
noncomputable def c1829tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810001988ca058a76776ca8000f2dd32c0003e774cb067592ddb2a18a74b76ca800000000600000533118001d800232a19d66776ca8
noncomputable def c1829tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x6e5b91e00008cee478000006538200011194e080006e45382000e04676c4eceeed9db100019dc8a040006e9989d000f9dcb6c4ec56ed9db9
noncomputable def c1829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 79110785) c1829tll c1829tlr
noncomputable def c1829trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x766e5ba4b01d88cee92c003cb72617000f9dc985cec56e9974701d94cc543c003800361701d96cee5d8ec5000040301d8000143c003e623617
noncomputable def c1829trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x19d667765673b3bbb659bd8a74b74567629d9dd159d9d64b76567eb15b96ed6fac5233bb5b5395b96ed4d4e5233bb5353956ceed4fac55b3bb5b
noncomputable def c1829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31771048523) c1829trl c1829trr
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31771049642) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x5b3b4677b96f76cee9902339dda5bb677496e99dca5b953310011988c0018000), (unpackWindows 7 3 5 0x76758a733ac01d876280038000), c1829t⟩
theorem c1829tll_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tll.values = true := by
  decide +kernel
theorem c1829tlr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tlr.values = true := by
  decide +kernel
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 79110785) c1829tll c1829tlr (by decide +kernel) c1829tll_closed c1829tlr_closed
theorem c1829trl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trl.values = true := by
  decide +kernel
theorem c1829trr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trr.values = true := by
  decide +kernel
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31771048523) c1829trl c1829trr (by decide +kernel) c1829trl_closed c1829trr_closed
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31771049642) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 5528799217
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf1033f400f10c3c40cf133cc03f30000c0c03003cc00f31
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cc00f33c3c3f0f00f0f03c300fc803cec000cc3c3
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 2) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 5531847237
noncomputable def c1831tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc3c03f0cfc333000c30300cc00f0
noncomputable def c1831tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7f0c03c730c3033c0c0c30f0c
noncomputable def c1831tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c1831tlll c1831tllr
noncomputable def c1831tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8032c0c8ff1f3c43f1cfc7ff1
noncomputable def c1831tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcb3f23fcbf320ccb3323cc83f2
noncomputable def c1831tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1831tlrl c1831tlrr
noncomputable def c1831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1831tll c1831tlr
noncomputable def c1831trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf38f0efc3830ec038c0ef03b30e
noncomputable def c1831trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3033c0cc033f3bfce000fc03
noncomputable def c1831trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1831trll c1831trlr
noncomputable def c1831trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c00fc03cfc3330fcc30f0ffc3
noncomputable def c1831trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1831trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13071) c1831trrl c1831trrr
noncomputable def c1831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1831trl c1831trr
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1831t⟩
theorem c1831tlll_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlll.values = true := by
  decide +kernel
theorem c1831tllr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tllr.values = true := by
  decide +kernel
theorem c1831tll_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c1831tlll c1831tllr (by decide +kernel) c1831tlll_closed c1831tllr_closed
theorem c1831tlrl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlrl.values = true := by
  decide +kernel
theorem c1831tlrr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlrr.values = true := by
  decide +kernel
theorem c1831tlr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1831tlrl c1831tlrr (by decide +kernel) c1831tlrl_closed c1831tlrr_closed
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1831tll c1831tlr (by decide +kernel) c1831tll_closed c1831tlr_closed
theorem c1831trll_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trll.values = true := by
  decide +kernel
theorem c1831trlr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trlr.values = true := by
  decide +kernel
theorem c1831trl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1831trll c1831trlr (by decide +kernel) c1831trll_closed c1831trlr_closed
theorem c1831trrl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trrl.values = true := by
  decide +kernel
theorem c1831trrr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trrr.values = true := by
  decide +kernel
theorem c1831trr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13071) c1831trrl c1831trrr (by decide +kernel) c1831trrl_closed c1831trrr_closed
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1831trl c1831trr (by decide +kernel) c1831trl_closed c1831trr_closed
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 5531847277
noncomputable def c1832t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3003c30cf00f3b00030cf0c30f103cc80f0c000c0c030003c403f2
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1832t⟩
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 2) c1832t.values = true := by
  decide +kernel
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 5531847297
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc830f1033c43cf133cc00f0c000c0c03003cc000f1
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf3003ccf0f0c33f03c300f3b000300f0c33c3
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 2) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 5531847337
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc800f10c3c4cc30000c0c030030c00f0c
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cc00f3303f0f0300f3b0003c300c33c3
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 5531847377
noncomputable def c1835tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c70f133c7f0ccc30f0c03c7c0cc030c0cccc0030c0c0330003030c
noncomputable def c1835tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ec038c0effcb3f23fc800efccb3323ccbc32c0c8c320cc83f2
noncomputable def c1835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1835tll c1835tlr
noncomputable def c1835trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3fc0c0c30c0cc03f00cf03ff3b3ce3f3bf0ecc38f0e0f38003
noncomputable def c1835trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfcc3f00f0c3ffc30f0cfc3003c0cf
noncomputable def c1835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c1835trl c1835trr
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1835t⟩
theorem c1835tll_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tll.values = true := by
  decide +kernel
theorem c1835tlr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tlr.values = true := by
  decide +kernel
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1835tll c1835tlr (by decide +kernel) c1835tll_closed c1835tlr_closed
theorem c1835trl_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835trl.values = true := by
  decide +kernel
theorem c1835trr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835trr.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c1835trl c1835trr (by decide +kernel) c1835trl_closed c1835trr_closed
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 5531847397
noncomputable def c1836tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc830f103cc80f0c000c0c030330c000f1
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cc00f3303f0f03c000c0c03c300c33c3
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1836t⟩
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 2) c1836tl.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 2) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 2) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 5531847457
noncomputable def c1837tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc0f0c3cf0f333000c30300cc003c
noncomputable def c1837tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7f3103c7c313cf3f3c30c4f31
noncomputable def c1837tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13116) c1837tlll c1837tllr
noncomputable def c1837tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333230cbc320cc8032f3c4ff1ffc7032
noncomputable def c1837tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303800ec038ff2fcc83f2cfcbff2
noncomputable def c1837tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1837tlrl c1837tlrr
noncomputable def c1837tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1837tll c1837tlr
noncomputable def c1837trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cec338ccef33bf0e0c3b30e3c380ce
noncomputable def c1837trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c3033c0cc033f3bfce000fc03
noncomputable def c1837trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1837trll c1837trlr
noncomputable def c1837trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c00fc03cfc3330fcc30f0ffc3
noncomputable def c1837trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c1837trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13071) c1837trrl c1837trrr
noncomputable def c1837tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 195) c1837trl c1837trr
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1837t⟩
theorem c1837tlll_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tlll.values = true := by
  decide +kernel
theorem c1837tllr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tllr.values = true := by
  decide +kernel
theorem c1837tll_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13116) c1837tlll c1837tllr (by decide +kernel) c1837tlll_closed c1837tllr_closed
theorem c1837tlrl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tlrl.values = true := by
  decide +kernel
theorem c1837tlrr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tlrr.values = true := by
  decide +kernel
theorem c1837tlr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1837tlrl c1837tlrr (by decide +kernel) c1837tlrl_closed c1837tlrr_closed
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1837tll c1837tlr (by decide +kernel) c1837tll_closed c1837tlr_closed
theorem c1837trll_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837trll.values = true := by
  decide +kernel
theorem c1837trlr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837trlr.values = true := by
  decide +kernel
theorem c1837trl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1837trll c1837trlr (by decide +kernel) c1837trll_closed c1837trlr_closed
theorem c1837trrl_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837trrl.values = true := by
  decide +kernel
theorem c1837trrr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837trrr.values = true := by
  decide +kernel
theorem c1837trr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13071) c1837trrl c1837trrr (by decide +kernel) c1837trrl_closed c1837trrr_closed
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 195) c1837trl c1837trr (by decide +kernel) c1837trl_closed c1837trr_closed
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 5531847477
noncomputable def c1838tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03c000f0303c3c0f0cc30000c0c030f00c3cc30
noncomputable def c1838tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4ff3cffcf00f3c0f0f0fc3cff0f03f3c
noncomputable def c1838tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3132) c1838tlll c1838tllr
noncomputable def c1838tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc32fc0c80c320f0c830323c3c7f0f1000c8f032
noncomputable def c1838tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc833f23cfcbff3203cc83f323fcc803f2
noncomputable def c1838tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261170) c1838tlrl c1838tlrr
noncomputable def c1838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1838tll c1838tlr
noncomputable def c1838trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0e3f03bfc0e03c380c0e0c038f00efc0383c0e
noncomputable def c1838trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00f00030c00cf3ceffc3803ce0cf3bf3ce
noncomputable def c1838trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65294) c1838trll c1838trlr
noncomputable def c1838trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33c30fc0cff03ffc0ffc03c300c3c033f00f0f03
noncomputable def c1838trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33c30cf3c33ccc0ffcf0cc00ff003fcc0f
noncomputable def c1838trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62403) c1838trrl c1838trrr
noncomputable def c1838tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c1838trl c1838trr
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 14) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 6 3 2 0xfcf0fc300), c1838t⟩
theorem c1838tlll_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tlll.values = true := by
  decide +kernel
theorem c1838tllr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tllr.values = true := by
  decide +kernel
theorem c1838tll_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3132) c1838tlll c1838tllr (by decide +kernel) c1838tlll_closed c1838tllr_closed
theorem c1838tlrl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tlrl.values = true := by
  decide +kernel
theorem c1838tlrr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tlrr.values = true := by
  decide +kernel
theorem c1838tlr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261170) c1838tlrl c1838tlrr (by decide +kernel) c1838tlrl_closed c1838tlrr_closed
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1838tll c1838tlr (by decide +kernel) c1838tll_closed c1838tlr_closed
theorem c1838trll_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trll.values = true := by
  decide +kernel
theorem c1838trlr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trlr.values = true := by
  decide +kernel
theorem c1838trl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65294) c1838trll c1838trlr (by decide +kernel) c1838trll_closed c1838trlr_closed
theorem c1838trrl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trrl.values = true := by
  decide +kernel
theorem c1838trrr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trrr.values = true := by
  decide +kernel
theorem c1838trr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62403) c1838trrl c1838trrr (by decide +kernel) c1838trrl_closed c1838trrr_closed
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c1838trl c1838trr (by decide +kernel) c1838trl_closed c1838trr_closed
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 14) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 5531847497
noncomputable def c1839tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3c70f133c7f3cccf0f3c03c7c3cc0f0c3cccc0030c0c033000f033c
noncomputable def c1839tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ec038c0effcb3f23fc800efccb3323ccbc32c0c8c320cc83f2
noncomputable def c1839tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1839tll c1839tlr
noncomputable def c1839trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc3fc0c0c30c0cc03f00cf03ff3b3ce3f3bf0ecc38f0e0f38003
noncomputable def c1839trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfcc3f00f0c3ffc30f0cfc3003c0cf
noncomputable def c1839tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c1839trl c1839trr
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1839t⟩
theorem c1839tll_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tll.values = true := by
  decide +kernel
theorem c1839tlr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tlr.values = true := by
  decide +kernel
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1839tll c1839tlr (by decide +kernel) c1839tll_closed c1839tlr_closed
theorem c1839trl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839trl.values = true := by
  decide +kernel
theorem c1839trr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839trr.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c1839trl c1839trr (by decide +kernel) c1839trl_closed c1839trr_closed
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 5531847537
noncomputable def c1840tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xee56776cb00000000ca04fd76e56ca83f5d9ddb2a0ee56e56cb00001b952270000677489c000000006000004a911800001ba446000770008ca8
noncomputable def c1840tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x677291e00008cee47800044653820001b948e08000677238201fb2b676e407eeed9db901dd2b676a40776ed9da9000e04676e40000065382
noncomputable def c1840tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86127233) c1840tll c1840tlr
noncomputable def c1840trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3e772a4b000e8cee92c003d2237173b95b95191cee5677464701dd2a4543c0776e9150f000f6cee5d8ee5000040301dc000143c0038003717
noncomputable def c1840trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1fbbb65dbcfd76e565673f5d9dd959c07ecad976feb959dcad6fae5233bb5b72999dcad4dca6233bb5372996ceed4fae55b3bb5b
noncomputable def c1840tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1035188811) c1840trl c1840trr
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1035189946) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xb6768cef76ccad902339ddb72b6774dca99dcb748ca910011488c0018000), (unpackWindows 6 3 5 0x7e9fae01dc77280038000), c1840t⟩
theorem c1840tll_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tll.values = true := by
  decide +kernel
theorem c1840tlr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tlr.values = true := by
  decide +kernel
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86127233) c1840tll c1840tlr (by decide +kernel) c1840tll_closed c1840tlr_closed
theorem c1840trl_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trl.values = true := by
  decide +kernel
theorem c1840trr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840trr.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1035188811) c1840trl c1840trr (by decide +kernel) c1840trl_closed c1840trr_closed
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 2) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1035189946) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 5531847557
noncomputable def c1841tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf320c3c40cf10f3c40f3c000c0c03033cc000f1
noncomputable def c1841tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33ccf0f0c33c33c300f3b0003c0f0cc00f
noncomputable def c1841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c1841tl c1841tr
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c1841t⟩
theorem c1841tl_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tl.values = true := by
  decide +kernel
theorem c1841tr_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tr.values = true := by
  decide +kernel
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c1841tl c1841tr (by decide +kernel) c1841tl_closed c1841tr_closed
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 5531847597
noncomputable def c1842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cc803f20c3c40cf10f3c4cf3003cf00330000c0c03030cc000f1
noncomputable def c1842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cc00f30c3ccf0fc330f03c3c000f00c30330c33c3
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c1842t⟩
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tl.values = true := by
  decide +kernel
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tr.values = true := by
  decide +kernel
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 5535047217
noncomputable def c1843t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf3003ccc0f03c0f0003c300f0f0300fc800f10c3c40c30000c0c030330c003ce
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c1843t⟩
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843t.values = true := by
  decide +kernel
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 5541447237
noncomputable def c1844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f133c7cf13333ccc00c3030c0300f1
noncomputable def c1844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c003c03cccfcff8ffe3fcbff20ffbffe
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1844t⟩
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tl.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844tr.values = true := by
  decide +kernel
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 1) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 5541447297
noncomputable def c1845tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2f3300f100c303033330f1
noncomputable def c1845tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333cffeffc83fecffbffe
noncomputable def c1845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1845tl c1845tr
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1845t⟩
theorem c1845tl_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tl.values = true := by
  decide +kernel
theorem c1845tr_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845tr.values = true := by
  decide +kernel
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 1) c1845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1845tl c1845tr (by decide +kernel) c1845tl_closed c1845tr_closed
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 5541447337
noncomputable def c1846t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33cc00f3303f0c0300ffb0003c0c0c30f10c33000f1330c00030300c00c3000c3003f2
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c1846t⟩
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 2) c1846t.values = true := by
  decide +kernel
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 5541447397
noncomputable def c1847tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf100fc800f10c3c40cf130cc030cc000c0c03000cc03ccc
noncomputable def c1847tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c030f30c3c30cf0330f0cc3c000c00c3c030cc00f
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1847t⟩
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tl.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tr.values = true := by
  decide +kernel
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
noncomputable def c1848M : Machine 4 := unpackMachine4 5541447537
noncomputable def c1848tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15cbeb314c60016ca85760005b2a0000232facc531997d72a007865f5ca80000000060000065f518001e000232a15d865f5ca8
noncomputable def c1848tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20a9beb97ec00260465fb0009beb97ec62a6fae5fb0f055b2facc3c155cbeb33b05572facc63156cbeb33b055b2facc
noncomputable def c1848tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702240647884) c1848tlll c1848tllr
noncomputable def c1848tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x62bafae77060a602d9db1000e0467704003beb9dc16298fae76c60a63eb9db182a60b65fb000000032810000fa8ca058a602d9db1
noncomputable def c1848tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b05573beb200015cee6798c5573beb23c155cefac8000546538262ba0b677060ae82d9dc100000194e08000233b99e
noncomputable def c1848tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2245931015617) c1848tlrl c1848tlrr
noncomputable def c1848tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1694770239468) c1848tll c1848tlr
noncomputable def c1848trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1e0000143cf055b3b9f6ec156cee7d8f0500004033c155cee7dbb05573b9f63c156cefacbb055b3beb263155cee7d98c55b3b9f6
noncomputable def c1848trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20a602d963f6298fae58fe0a63eb963f62980b658fd8a6011963f000e000e05c003bea381763140002c8e0a6011963f
noncomputable def c1848trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32319165711) c1848trll c1848trlr
noncomputable def c1848trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18c50000b5b63156cbd95cf055b2f657ec156cbd95cf05572f6573c148cbd95fb05232f65763155cbd95fb05572f657
noncomputable def c1848trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20ae82d986f62bafae61be0aebeb986f62ba0b661bd4c600165675318002159d4c665f5567576197d559d5d80016567
noncomputable def c1848trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4055791307611) c1848trrl c1848trrr
noncomputable def c1848tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702186120791) c1848trl c1848trr
noncomputable def c1848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702244892338) c1848tl c1848tr
noncomputable def c1848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x5b2fae408c8016cbeb6cbeb97a32f0010fa8c0018000), (unpackWindows 12 3 5 0x82bac5755d800f0531905318a6760a3c14c6280038000), c1848t⟩
theorem c1848tlll_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tlll.values = true := by
  decide +kernel
theorem c1848tllr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tllr.values = true := by
  decide +kernel
theorem c1848tll_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702240647884) c1848tlll c1848tllr (by decide +kernel) c1848tlll_closed c1848tllr_closed
theorem c1848tlrl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tlrl.values = true := by
  decide +kernel
theorem c1848tlrr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tlrr.values = true := by
  decide +kernel
theorem c1848tlr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2245931015617) c1848tlrl c1848tlrr (by decide +kernel) c1848tlrl_closed c1848tlrr_closed
theorem c1848tl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1694770239468) c1848tll c1848tlr (by decide +kernel) c1848tll_closed c1848tlr_closed
theorem c1848trll_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trll.values = true := by
  decide +kernel
theorem c1848trlr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trlr.values = true := by
  decide +kernel
theorem c1848trl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32319165711) c1848trll c1848trlr (by decide +kernel) c1848trll_closed c1848trlr_closed
theorem c1848trrl_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trrl.values = true := by
  decide +kernel
theorem c1848trrr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trrr.values = true := by
  decide +kernel
theorem c1848trr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4055791307611) c1848trrl c1848trrr (by decide +kernel) c1848trrl_closed c1848trrr_closed
theorem c1848tr_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702186120791) c1848trl c1848trr (by decide +kernel) c1848trl_closed c1848trr_closed
theorem c1848t_closed : every (GhostNGram.checkLocal c1848M c1848S 2) c1848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702244892338) c1848tl c1848tr (by decide +kernel) c1848tl_closed c1848tr_closed
noncomputable def c1848 : VerifiedNonhalting4 := ⟨c1848M,
  GhostNGram.check_neverHalts c1848M c1848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1848t_closed)⟩
noncomputable def c1849M : Machine 4 := unpackMachine4 5541447577
noncomputable def c1849tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf1f3c43f2f3f00f100c303033f30f1
noncomputable def c1849tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf000f00f333cffeffc83fecffbffe
noncomputable def c1849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1849tl c1849tr
noncomputable def c1849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1849t⟩
theorem c1849tl_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tl.values = true := by
  decide +kernel
theorem c1849tr_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849tr.values = true := by
  decide +kernel
theorem c1849t_closed : every (GhostNGram.checkLocal c1849M c1849S 1) c1849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1849tl c1849tr (by decide +kernel) c1849tl_closed c1849tr_closed
noncomputable def c1849 : VerifiedNonhalting4 := ⟨c1849M,
  GhostNGram.check_neverHalts c1849M c1849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1849t_closed)⟩
noncomputable def c1850M : Machine 4 := unpackMachine4 5541447597
noncomputable def c1850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff20ffb3f2f3c43f23fc80f1c3c4cfc00c3030f3f0cf1
noncomputable def c1850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033c0033ffbffe003f0cf
noncomputable def c1850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1850tl c1850tr
noncomputable def c1850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1850t⟩
theorem c1850tl_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tl.values = true := by
  decide +kernel
theorem c1850tr_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850tr.values = true := by
  decide +kernel
theorem c1850t_closed : every (GhostNGram.checkLocal c1850M c1850S 1) c1850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1850tl c1850tr (by decide +kernel) c1850tl_closed c1850tr_closed
noncomputable def c1850 : VerifiedNonhalting4 := ⟨c1850M,
  GhostNGram.check_neverHalts c1850M c1850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1850t_closed)⟩
noncomputable def c1851M : Machine 4 := unpackMachine4 5544711217
noncomputable def c1851tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbff2f3343f2cfc8cf1f3c40f100c3030c3c4ccd
noncomputable def c1851tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe000f00f0ffb3feccf8f3efcf8ffe
noncomputable def c1851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1851tl c1851tr
noncomputable def c1851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1851t⟩
theorem c1851tl_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tl.values = true := by
  decide +kernel
theorem c1851tr_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851tr.values = true := by
  decide +kernel
theorem c1851t_closed : every (GhostNGram.checkLocal c1851M c1851S 1) c1851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1851tl c1851tr (by decide +kernel) c1851tl_closed c1851tr_closed
noncomputable def c1851 : VerifiedNonhalting4 := ⟨c1851M,
  GhostNGram.check_neverHalts c1851M c1851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1851t_closed)⟩
noncomputable def c1852M : Machine 4 := unpackMachine4 5544719217
noncomputable def c1852tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ccd00fc80cf10f3c430cd30cc000f1000c0c03000cc030f1
noncomputable def c1852tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c030f30c3c30cf0330f0cc3c000c00c3c030cc00f
noncomputable def c1852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1852tl c1852tr
noncomputable def c1852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1852t⟩
theorem c1852tl_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tl.values = true := by
  decide +kernel
theorem c1852tr_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852tr.values = true := by
  decide +kernel
theorem c1852t_closed : every (GhostNGram.checkLocal c1852M c1852S 2) c1852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1852tl c1852tr (by decide +kernel) c1852tl_closed c1852tr_closed
noncomputable def c1852 : VerifiedNonhalting4 := ⟨c1852M,
  GhostNGram.check_neverHalts c1852M c1852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1852t_closed)⟩
noncomputable def c1853M : Machine 4 := unpackMachine4 5544759217
noncomputable def c1853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0fcb0fdf3c40fd33f40f1c3c4c3000c3030f0c0cf1
noncomputable def c1853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc00f00ff03cffefff83fe3fcbff2cff8003
noncomputable def c1853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1853tl c1853tr
noncomputable def c1853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1853t⟩
theorem c1853tl_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tl.values = true := by
  decide +kernel
theorem c1853tr_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853tr.values = true := by
  decide +kernel
theorem c1853t_closed : every (GhostNGram.checkLocal c1853M c1853S 1) c1853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1853tl c1853tr (by decide +kernel) c1853tl_closed c1853tr_closed
noncomputable def c1853 : VerifiedNonhalting4 := ⟨c1853M,
  GhostNGram.check_neverHalts c1853M c1853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1853t_closed)⟩
noncomputable def c1854M : Machine 4 := unpackMachine4 5544799217
noncomputable def c1854tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff20ffb3f2f3f43f23fc8cf1f3c40f100c3030c3c4cfd
noncomputable def c1854tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3f00f033c0033ffbffe003f0cf
noncomputable def c1854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c1854tl c1854tr
noncomputable def c1854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1854t⟩
theorem c1854tl_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tl.values = true := by
  decide +kernel
theorem c1854tr_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854tr.values = true := by
  decide +kernel
theorem c1854t_closed : every (GhostNGram.checkLocal c1854M c1854S 1) c1854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c1854tl c1854tr (by decide +kernel) c1854tl_closed c1854tr_closed
noncomputable def c1854 : VerifiedNonhalting4 := ⟨c1854M,
  GhostNGram.check_neverHalts c1854M c1854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1854t_closed)⟩
noncomputable def c1855M : Machine 4 := unpackMachine4 5547847237
noncomputable def c1855tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2f3c7c320fc80f1c3c4c0c00c3030f030cf1
noncomputable def c1855tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf000fc03c03f3fe3ffbcfef0f8cfe0ffbffe
noncomputable def c1855t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1855tl c1855tr
noncomputable def c1855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1855t⟩
theorem c1855tl_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tl.values = true := by
  decide +kernel
theorem c1855tr_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855tr.values = true := by
  decide +kernel
theorem c1855t_closed : every (GhostNGram.checkLocal c1855M c1855S 1) c1855t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1855tl c1855tr (by decide +kernel) c1855tl_closed c1855tr_closed
noncomputable def c1855 : VerifiedNonhalting4 := ⟨c1855M,
  GhostNGram.check_neverHalts c1855M c1855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1855t_closed)⟩
noncomputable def c1856M : Machine 4 := unpackMachine4 5547847277
noncomputable def c1856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2f0c83f200c8cf1f3c703203c4c0cf03000c00c3030c0330f1
noncomputable def c1856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff00c003300f00f3ff83fecff8cfeffcbc3ef3fbffe
noncomputable def c1856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1856tl c1856tr
noncomputable def c1856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1856t⟩
theorem c1856tl_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tl.values = true := by
  decide +kernel
theorem c1856tr_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856tr.values = true := by
  decide +kernel
theorem c1856t_closed : every (GhostNGram.checkLocal c1856M c1856S 1) c1856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1856tl c1856tr (by decide +kernel) c1856tl_closed c1856tr_closed
noncomputable def c1856 : VerifiedNonhalting4 := ⟨c1856M,
  GhostNGram.check_neverHalts c1856M c1856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1856t_closed)⟩
noncomputable def c1857M : Machine 4 := unpackMachine4 5547847337
noncomputable def c1857tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c7f00c003c4300c000c0c03000030f00c
noncomputable def c1857tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33ff0033003c03fe00fc8f03e0c3fb0003
noncomputable def c1857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c1857tl c1857tr
noncomputable def c1857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c1857t⟩
theorem c1857tl_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tl.values = true := by
  decide +kernel
theorem c1857tr_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857tr.values = true := by
  decide +kernel
theorem c1857t_closed : every (GhostNGram.checkLocal c1857M c1857S 2) c1857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c1857tl c1857tr (by decide +kernel) c1857tl_closed c1857tr_closed
noncomputable def c1857 : VerifiedNonhalting4 := ⟨c1857M,
  GhostNGram.check_neverHalts c1857M c1857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1857t_closed)⟩
noncomputable def c1858M : Machine 4 := unpackMachine4 5547847377
noncomputable def c1858tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff20fc8c32f0cb3f233c40f1c3c4c0c00c3030f033cf1
noncomputable def c1858tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff00fffe000f00fcffbcfe0ffbc3ec0f8c3e33f8ffe
noncomputable def c1858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1858tl c1858tr
noncomputable def c1858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1858t⟩
theorem c1858tl_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tl.values = true := by
  decide +kernel
theorem c1858tr_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858tr.values = true := by
  decide +kernel
theorem c1858t_closed : every (GhostNGram.checkLocal c1858M c1858S 1) c1858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1858tl c1858tr (by decide +kernel) c1858tl_closed c1858tr_closed
noncomputable def c1858 : VerifiedNonhalting4 := ⟨c1858M,
  GhostNGram.check_neverHalts c1858M c1858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1858t_closed)⟩
noncomputable def c1859M : Machine 4 := unpackMachine4 5547847457
noncomputable def c1859tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcbc3233c7cf10fcbc3103c4c3c00c3030f0f30f1
noncomputable def c1859tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf000fc03c03f3fe3ffbcfef0f8cfe0ffbffe
noncomputable def c1859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1859tl c1859tr
noncomputable def c1859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1859t⟩
theorem c1859tl_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tl.values = true := by
  decide +kernel
theorem c1859tr_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859tr.values = true := by
  decide +kernel
theorem c1859t_closed : every (GhostNGram.checkLocal c1859M c1859S 1) c1859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1859tl c1859tr (by decide +kernel) c1859tl_closed c1859tr_closed
noncomputable def c1859 : VerifiedNonhalting4 := ⟨c1859M,
  GhostNGram.check_neverHalts c1859M c1859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1859t_closed)⟩
noncomputable def c1860M : Machine 4 := unpackMachine4 5547847477
noncomputable def c1860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2f3c7c320fc80f1c3c4c3c00c3030f0f0cf1
noncomputable def c1860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf000fc03c03f3fe3ffbcfef0f8cfe0ffbffe
noncomputable def c1860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1860tl c1860tr
noncomputable def c1860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1860t⟩
theorem c1860tl_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tl.values = true := by
  decide +kernel
theorem c1860tr_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860tr.values = true := by
  decide +kernel
theorem c1860t_closed : every (GhostNGram.checkLocal c1860M c1860S 1) c1860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1860tl c1860tr (by decide +kernel) c1860tl_closed c1860tr_closed
noncomputable def c1860 : VerifiedNonhalting4 := ⟨c1860M,
  GhostNGram.check_neverHalts c1860M c1860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1860t_closed)⟩
noncomputable def c1861M : Machine 4 := unpackMachine4 5547847497
noncomputable def c1861tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2f3c7c320fc80f1c3c4c3c00c3030f0f0cf1
noncomputable def c1861tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf000fc03c03f3fe3ffbcfef0f8cfe0ffbffe
noncomputable def c1861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1861tl c1861tr
noncomputable def c1861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1861t⟩
theorem c1861tl_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tl.values = true := by
  decide +kernel
theorem c1861tr_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861tr.values = true := by
  decide +kernel
theorem c1861t_closed : every (GhostNGram.checkLocal c1861M c1861S 1) c1861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1861tl c1861tr (by decide +kernel) c1861tl_closed c1861tr_closed
noncomputable def c1861 : VerifiedNonhalting4 := ⟨c1861M,
  GhostNGram.check_neverHalts c1861M c1861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1861t_closed)⟩
noncomputable def c1862M : Machine 4 := unpackMachine4 5547847537
noncomputable def c1862tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1e348c5596597ce0c3a348000071f3000748c5596597ce0c3974400085592c0000000000000c000000015659643000005d100021564b0000748000021f30
noncomputable def c1862tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x39744b00000855b2348c3885596595c01744b00000855b000000085596595c30e38e00001c7ce000005c02156594448c3970085596510748c3885596595c
noncomputable def c1862tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2561742337849319224) c1862tlll c1862tllr
noncomputable def c1862tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x1e36597e18d2a348c38071f8633a0000076597e18d2805d12c000001b220000006590c51c08000000021f8571e1d230e01c7e18ce9230e8c001c7e14948c38e00071f84e400001c00087e1491e38d265965f84c400000196590c5010001d265965f84c401e34996597e1318e38d265965f84c4000000000314702
noncomputable def c1862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 50433) c1862tll c1862tlr
noncomputable def c1862trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x38e38e000000708c00001c00000d217000007659643485c000748000000c0f00748c000000200d744b6c0000008030001d2559659303c748c38071f8578e00001700021f4619230e5c001c7d1860005d10000082df878e38d965f8634a8e38e36597e18d28e5d12c000001b7230e5d100001c2dfa348c38071f8578e
noncomputable def c1862trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x48c3a300071f4a1c78e38d96597d2878e38e365965f4a1c00078d96597d2878e38d255965931fcc3a348000070c7f0078e365965f4a1c01e349565964c7f8e348c215659399ce8d230000001c7300748c215659399d230e38000854e671d230e008559399e348c38021564e671e348c215659399c78e349565964c7f
noncomputable def c1862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 880703866046385751) c1862trl c1862trr
noncomputable def c1862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8506755671155530) c1862tl c1862tr
noncomputable def c1862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 6 0x71f65965f00021f00001c559659215659008559000215000008659643000003000000), (unpackWindows 25 4 6 0x8e38e31e38e30078e348c3a30001e348c3970000178e38d21e38d230e8d20078d20001d230e5d10005d130e38e48c38e8d230e1d230e8e348c1e348c00748c39744b01744b000007000000), c1862t⟩
theorem c1862tlll_closed : every (GhostNGram.checkLocal c1862M c1862S 3) c1862tlll.values = true := by
  decide +kernel
theorem c1862tllr_closed : every (GhostNGram.checkLocal c1862M c1862S 3) c1862tllr.values = true := by
  decide +kernel
theorem c1862tll_closed : every (GhostNGram.checkLocal c1862M c1862S 3) c1862tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2561742337849319224) c1862tlll c1862tllr (by decide +kernel) c1862tlll_closed c1862tllr_closed
theorem c1862tlr_closed : every (GhostNGram.checkLocal c1862M c1862S 3) c1862tlr.values = true := by
  decide +kernel
theorem c1862tl_closed : every (GhostNGram.checkLocal c1862M c1862S 3) c1862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 50433) c1862tll c1862tlr (by decide +kernel) c1862tll_closed c1862tlr_closed
theorem c1862trl_closed : every (GhostNGram.checkLocal c1862M c1862S 3) c1862trl.values = true := by
  decide +kernel
theorem c1862trr_closed : every (GhostNGram.checkLocal c1862M c1862S 3) c1862trr.values = true := by
  decide +kernel
theorem c1862tr_closed : every (GhostNGram.checkLocal c1862M c1862S 3) c1862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 880703866046385751) c1862trl c1862trr (by decide +kernel) c1862trl_closed c1862trr_closed
theorem c1862t_closed : every (GhostNGram.checkLocal c1862M c1862S 3) c1862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8506755671155530) c1862tl c1862tr (by decide +kernel) c1862tl_closed c1862tr_closed
noncomputable def c1862 : VerifiedNonhalting4 := ⟨c1862M,
  GhostNGram.check_neverHalts c1862M c1862S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1862t_closed)⟩
noncomputable def c1863M : Machine 4 := unpackMachine4 5547847577
noncomputable def c1863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc8c3ecfcbc320fc8ff233c40f1c3c4c3c00c3030f0f3cf1
noncomputable def c1863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc03fff8003c03c3fecff8cfe03fb0fef3f8ffe
noncomputable def c1863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1863tl c1863tr
noncomputable def c1863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1863t⟩
theorem c1863tl_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tl.values = true := by
  decide +kernel
theorem c1863tr_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863tr.values = true := by
  decide +kernel
theorem c1863t_closed : every (GhostNGram.checkLocal c1863M c1863S 1) c1863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1863tl c1863tr (by decide +kernel) c1863tl_closed c1863tr_closed
noncomputable def c1863 : VerifiedNonhalting4 := ⟨c1863M,
  GhostNGram.check_neverHalts c1863M c1863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1863t_closed)⟩
noncomputable def c1864M : Machine 4 := unpackMachine4 5547847597
noncomputable def c1864tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcbc3ecfcbc320fc8ff233c40f1c3c4c3c00c3030f0f3cf1
noncomputable def c1864tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c0cf003f00fc33fffe000f3fef3f83fe3ffbc03
noncomputable def c1864t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1864tl c1864tr
noncomputable def c1864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1864t⟩
theorem c1864tl_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tl.values = true := by
  decide +kernel
theorem c1864tr_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864tr.values = true := by
  decide +kernel
theorem c1864t_closed : every (GhostNGram.checkLocal c1864M c1864S 1) c1864t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1864tl c1864tr (by decide +kernel) c1864tl_closed c1864tr_closed
noncomputable def c1864 : VerifiedNonhalting4 := ⟨c1864M,
  GhostNGram.check_neverHalts c1864M c1864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1864t_closed)⟩
noncomputable def c1865M : Machine 4 := unpackMachine4 5551047217
noncomputable def c1865tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff2f3c43f2cfcb0f100c303003c4cf1
noncomputable def c1865tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fffe0ffb3fe3ff8003
noncomputable def c1865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c1865tl c1865tr
noncomputable def c1865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1865t⟩
theorem c1865tl_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tl.values = true := by
  decide +kernel
theorem c1865tr_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865tr.values = true := by
  decide +kernel
theorem c1865t_closed : every (GhostNGram.checkLocal c1865M c1865S 1) c1865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c1865tl c1865tr (by decide +kernel) c1865tl_closed c1865tr_closed
noncomputable def c1865 : VerifiedNonhalting4 := ⟨c1865M,
  GhostNGram.check_neverHalts c1865M c1865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1865t_closed)⟩
noncomputable def c1866M : Machine 4 := unpackMachine4 5557447217
noncomputable def c1866tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x62a177d6ec58acddf5bb1000e0456ec400000032810001778ca04003ddf5bb15418004aaa150656efaa856595bbeaa00760008aa80000000060000056ef18001d95bbeaa15960012aa8
noncomputable def c1866tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8314faddf9b2c53eb77e6cb152adf308ec54ab7cc283152adf308ec53eb77e68314fadf3080003eb779e3b14fadf3080003c6538262b20956ec4000006538200008adde7b2c53eb7cc2
noncomputable def c1866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1694367046577) c1866tll c1866tlr
noncomputable def c1866trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8314fade0ff2c53eb783fcb148ade0fcec522b783f83148ade0fcec53eb783f000f778d85c07656ef50f000e000d85cec5000040383152addf9b2c54ab77e601d8000143e0c50000923
noncomputable def c1866trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x62a0095597d8ac825565f62a177d597d596001255762a0045597d8acddf565f56595bbd55d506000855754195bbd55e0c5000094b83152ade0ff2c54ab783fcb14000252d5060012557
noncomputable def c1866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015032805439) c1866trl c1866trr
noncomputable def c1866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015032805350) c1866tl c1866tr
noncomputable def c1866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x956efadd15b8255bbea045400956ef0011778c0018000), (unpackWindows 10 3 5 0x18acb1505658a830076658a831476280038000), c1866t⟩
theorem c1866tll_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tll.values = true := by
  decide +kernel
theorem c1866tlr_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tlr.values = true := by
  decide +kernel
theorem c1866tl_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1694367046577) c1866tll c1866tlr (by decide +kernel) c1866tll_closed c1866tlr_closed
theorem c1866trl_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866trl.values = true := by
  decide +kernel
theorem c1866trr_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866trr.values = true := by
  decide +kernel
theorem c1866tr_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015032805439) c1866trl c1866trr (by decide +kernel) c1866trl_closed c1866trr_closed
theorem c1866t_closed : every (GhostNGram.checkLocal c1866M c1866S 2) c1866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015032805350) c1866tl c1866tr (by decide +kernel) c1866tl_closed c1866tr_closed
noncomputable def c1866 : VerifiedNonhalting4 := ⟨c1866M,
  GhostNGram.check_neverHalts c1866M c1866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1866t_closed)⟩
noncomputable def c1867M : Machine 4 := unpackMachine4 5560647217
noncomputable def c1867tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8320fbbeec400056ef281000efbbeec4ec83eefbb16658004aaa00000003281000000006000760008aa86418004aaa00003eef281
noncomputable def c1867tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcb335bbeec72c856efbb13b335bbeec60ccd6efbb1000f5bbeec4ec856efbb13b32fbbeec60ccbeefbb1cb32fbbeec60c856efbb1
noncomputable def c1867tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3489726921649) c1867tlll c1867tllr
noncomputable def c1867tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8adde78000006538200017794e080005df779e3b320956ec60cc8255bb13b200956ec60c80255bb1cb200956ec72cc8255bb1
noncomputable def c1867tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x764ab77e601d977ddf999065df77e6665977ddf999064ab7cc2641977df3099965df7cc201d92adf3099964ab7cc2
noncomputable def c1867tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31773916354) c1867tlrl c1867tlrr
noncomputable def c1867tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940661681) c1867tll c1867tlr
noncomputable def c1867trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x665977de0fe0c5000092301d977de0fd9065df783f000e000d85c003beef61766592addf98ec5000040301d8000143c003d6ef617
noncomputable def c1867trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x6658004955f2c5000094b6418002155d906001255764192ade0fd9964ab783f64188ade0fd99622b783f01d92ade0fe0c5000094b
noncomputable def c1867trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31711787071) c1867trll c1867trlr
noncomputable def c1867trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x83335bbd97e0c856ef65fcb215bbd97ceccd6ef65f8332fbbd97f2ccbeef65f8320fbbd97f2c83eef65f3b32fbbd97cec856ef65f
noncomputable def c1867trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32cc825565fcb20095597cecc825565f8332095597cec8025565f3b20045597e0c8011565fcb20045597e0c8025565f
noncomputable def c1867trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3490960045663) c1867trrl c1867trrr
noncomputable def c1867tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1015825757791) c1867trl c1867trr
noncomputable def c1867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719675877350) c1867tl c1867tr
noncomputable def c1867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x12add15bddf704aa045400956ef7dde00200018000), (unpackWindows 11 3 5 0x196660cc9d99cb210640ec8332c641803b00038000), c1867t⟩
theorem c1867tlll_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tlll.values = true := by
  decide +kernel
theorem c1867tllr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tllr.values = true := by
  decide +kernel
theorem c1867tll_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3489726921649) c1867tlll c1867tllr (by decide +kernel) c1867tlll_closed c1867tllr_closed
theorem c1867tlrl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tlrl.values = true := by
  decide +kernel
theorem c1867tlrr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tlrr.values = true := by
  decide +kernel
theorem c1867tlr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31773916354) c1867tlrl c1867tlrr (by decide +kernel) c1867tlrl_closed c1867tlrr_closed
theorem c1867tl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940661681) c1867tll c1867tlr (by decide +kernel) c1867tll_closed c1867tlr_closed
theorem c1867trll_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trll.values = true := by
  decide +kernel
theorem c1867trlr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trlr.values = true := by
  decide +kernel
theorem c1867trl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31711787071) c1867trll c1867trlr (by decide +kernel) c1867trll_closed c1867trlr_closed
theorem c1867trrl_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trrl.values = true := by
  decide +kernel
theorem c1867trrr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trrr.values = true := by
  decide +kernel
theorem c1867trr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3490960045663) c1867trrl c1867trrr (by decide +kernel) c1867trrl_closed c1867trrr_closed
theorem c1867tr_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1015825757791) c1867trl c1867trr (by decide +kernel) c1867trl_closed c1867trr_closed
theorem c1867t_closed : every (GhostNGram.checkLocal c1867M c1867S 2) c1867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719675877350) c1867tl c1867tr (by decide +kernel) c1867tl_closed c1867tr_closed
noncomputable def c1867 : VerifiedNonhalting4 := ⟨c1867M,
  GhostNGram.check_neverHalts c1867M c1867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1867t_closed)⟩
noncomputable def c1868M : Machine 4 := unpackMachine4 5563847217
noncomputable def c1868tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xffb3fecfc8ff2ffc8cf1f3c40f100c3030c3c43f2
noncomputable def c1868tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33c00ffff8003c03cccf
noncomputable def c1868t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1868tl c1868tr
noncomputable def c1868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1868t⟩
theorem c1868tl_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tl.values = true := by
  decide +kernel
theorem c1868tr_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868tr.values = true := by
  decide +kernel
theorem c1868t_closed : every (GhostNGram.checkLocal c1868M c1868S 1) c1868t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1868tl c1868tr (by decide +kernel) c1868tl_closed c1868tr_closed
noncomputable def c1868 : VerifiedNonhalting4 := ⟨c1868M,
  GhostNGram.check_neverHalts c1868M c1868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1868t_closed)⟩
noncomputable def c1869M : Machine 4 := unpackMachine4 5567047217
noncomputable def c1869tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f20c3c40cf10f3c4cf30000c0c03003cc000f1
noncomputable def c1869tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33ccf0f0c33f0fc3c000f03c303f0cc00f
noncomputable def c1869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1869tl c1869tr
noncomputable def c1869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1869t⟩
theorem c1869tl_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tl.values = true := by
  decide +kernel
theorem c1869tr_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869tr.values = true := by
  decide +kernel
theorem c1869t_closed : every (GhostNGram.checkLocal c1869M c1869S 2) c1869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1869tl c1869tr (by decide +kernel) c1869tl_closed c1869tr_closed
noncomputable def c1869 : VerifiedNonhalting4 := ⟨c1869M,
  GhostNGram.check_neverHalts c1869M c1869S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1869t_closed)⟩
noncomputable def c1870M : Machine 4 := unpackMachine4 5573447257
noncomputable def c1870tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c83f2c3cb0f103c8cf2f0c703130c700c00c000c00c40f1
noncomputable def c1870tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fc00f00ff03cccef3380ce3fcbff2c338003
noncomputable def c1870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1870tl c1870tr
noncomputable def c1870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1870t⟩
theorem c1870tl_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tl.values = true := by
  decide +kernel
theorem c1870tr_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870tr.values = true := by
  decide +kernel
theorem c1870t_closed : every (GhostNGram.checkLocal c1870M c1870S 1) c1870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1870tl c1870tr (by decide +kernel) c1870tl_closed c1870tr_closed
noncomputable def c1870 : VerifiedNonhalting4 := ⟨c1870M,
  GhostNGram.check_neverHalts c1870M c1870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1870t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
