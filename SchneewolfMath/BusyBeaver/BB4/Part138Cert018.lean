import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part138
noncomputable def c1696M : Machine 4 := unpackMachine4 14552787217
noncomputable def c1696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40c100f433df3c3ff000c3c30fcc0301
noncomputable def c1696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccc33f0cc3f0f38c0300c833203c8f03
noncomputable def c1696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1696tl c1696tr
noncomputable def c1696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1696t⟩
theorem c1696tl_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tl.values = true := by
  decide +kernel
theorem c1696tr_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696tr.values = true := by
  decide +kernel
theorem c1696t_closed : every (GhostNGram.checkLocal c1696M c1696S 1) c1696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1696tl c1696tr (by decide +kernel) c1696tl_closed c1696tr_closed
noncomputable def c1696 : VerifiedNonhalting4 := ⟨c1696M,
  GhostNGram.check_neverHalts c1696M c1696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1696t_closed)⟩
noncomputable def c1697M : Machine 4 := unpackMachine4 14555987217
noncomputable def c1697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcfc330fc3ce0cc80f2330ccfd030433df3c0030f0c3f30ffc0ffd
noncomputable def c1697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1697t⟩
theorem c1697t_closed : every (GhostNGram.checkLocal c1697M c1697S 1) c1697t.values = true := by
  decide +kernel
noncomputable def c1697 : VerifiedNonhalting4 := ⟨c1697M,
  GhostNGram.check_neverHalts c1697M c1697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1697t_closed)⟩
noncomputable def c1698M : Machine 4 := unpackMachine4 14559187217
noncomputable def c1698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff40c100f433df3c3ff000c3c30fcc0001
noncomputable def c1698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccc33f0cc3f300c3030cc80f20f38f03
noncomputable def c1698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1698tl c1698tr
noncomputable def c1698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1698t⟩
theorem c1698tl_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tl.values = true := by
  decide +kernel
theorem c1698tr_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698tr.values = true := by
  decide +kernel
theorem c1698t_closed : every (GhostNGram.checkLocal c1698M c1698S 1) c1698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1698tl c1698tr (by decide +kernel) c1698tl_closed c1698tr_closed
noncomputable def c1698 : VerifiedNonhalting4 := ⟨c1698M,
  GhostNGram.check_neverHalts c1698M c1698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1698t_closed)⟩
noncomputable def c1699M : Machine 4 := unpackMachine4 14568787217
noncomputable def c1699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcfc330fc3fe0cc80f2330ccfd030433df3c0030f0c3f30ffc0ffd
noncomputable def c1699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1699t⟩
theorem c1699t_closed : every (GhostNGram.checkLocal c1699M c1699S 1) c1699t.values = true := by
  decide +kernel
noncomputable def c1699 : VerifiedNonhalting4 := ⟨c1699M,
  GhostNGram.check_neverHalts c1699M c1699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1699t_closed)⟩
noncomputable def c1700M : Machine 4 := unpackMachine4 14571987217
noncomputable def c1700tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c833fdfc0c803323c0f7f03d000c0f0f000304033d
noncomputable def c1700tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f03ffbf0030c30ff0fefc0f830fe3c3f833fe
noncomputable def c1700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1700tl c1700tr
noncomputable def c1700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c1700t⟩
theorem c1700tl_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tl.values = true := by
  decide +kernel
theorem c1700tr_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700tr.values = true := by
  decide +kernel
theorem c1700t_closed : every (GhostNGram.checkLocal c1700M c1700S 2) c1700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1700tl c1700tr (by decide +kernel) c1700tl_closed c1700tr_closed
noncomputable def c1700 : VerifiedNonhalting4 := ⟨c1700M,
  GhostNGram.check_neverHalts c1700M c1700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1700t_closed)⟩
noncomputable def c1701M : Machine 4 := unpackMachine4 14581587217
noncomputable def c1701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33dffc00c10f07cf000c3c30fcc03f0
noncomputable def c1701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcfc330fc3fe3ff433203c8cc3
noncomputable def c1701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1701tl c1701tr
noncomputable def c1701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1701t⟩
theorem c1701tl_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tl.values = true := by
  decide +kernel
theorem c1701tr_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701tr.values = true := by
  decide +kernel
theorem c1701t_closed : every (GhostNGram.checkLocal c1701M c1701S 1) c1701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1701tl c1701tr (by decide +kernel) c1701tl_closed c1701tr_closed
noncomputable def c1701 : VerifiedNonhalting4 := ⟨c1701M,
  GhostNGram.check_neverHalts c1701M c1701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1701t_closed)⟩
noncomputable def c1702M : Machine 4 := unpackMachine4 14584787217
noncomputable def c1702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf40c10f07cf000c3c30fcc3ff0
noncomputable def c1702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcfc330fc3fe3ff433203c8cc3
noncomputable def c1702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1702tl c1702tr
noncomputable def c1702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1702t⟩
theorem c1702tl_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tl.values = true := by
  decide +kernel
theorem c1702tr_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702tr.values = true := by
  decide +kernel
theorem c1702t_closed : every (GhostNGram.checkLocal c1702M c1702S 1) c1702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1702tl c1702tr (by decide +kernel) c1702tl_closed c1702tr_closed
noncomputable def c1702 : VerifiedNonhalting4 := ⟨c1702M,
  GhostNGram.check_neverHalts c1702M c1702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1702t_closed)⟩
noncomputable def c1703M : Machine 4 := unpackMachine4 14591187217
noncomputable def c1703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff40c100f433df3c3ff000c3c30fcc0301
noncomputable def c1703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc3c33f0cc3f300cf030cc80f20ff8cc3
noncomputable def c1703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1703tl c1703tr
noncomputable def c1703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1703t⟩
theorem c1703tl_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tl.values = true := by
  decide +kernel
theorem c1703tr_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703tr.values = true := by
  decide +kernel
theorem c1703t_closed : every (GhostNGram.checkLocal c1703M c1703S 1) c1703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1703tl c1703tr (by decide +kernel) c1703tl_closed c1703tr_closed
noncomputable def c1703 : VerifiedNonhalting4 := ⟨c1703M,
  GhostNGram.check_neverHalts c1703M c1703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1703t_closed)⟩
noncomputable def c1704M : Machine 4 := unpackMachine4 15813587217
noncomputable def c1704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3307cc1f007f0103070f00fc333000c303003c33f0
noncomputable def c1704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f3c38cc33f0c0f2303833d3f07fc10cc830e
noncomputable def c1704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1704tl c1704tr
noncomputable def c1704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1704t⟩
theorem c1704tl_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tl.values = true := by
  decide +kernel
theorem c1704tr_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704tr.values = true := by
  decide +kernel
theorem c1704t_closed : every (GhostNGram.checkLocal c1704M c1704S 1) c1704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1704tl c1704tr (by decide +kernel) c1704tl_closed c1704tr_closed
noncomputable def c1704 : VerifiedNonhalting4 := ⟨c1704M,
  GhostNGram.check_neverHalts c1704M c1704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1704t_closed)⟩
noncomputable def c1705M : Machine 4 := unpackMachine4 18389587217
noncomputable def c1705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3ff30cc3ffc0c0cef00ccc30cc833d3cf40c100c033030f40f2
noncomputable def c1705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1705t⟩
theorem c1705t_closed : every (GhostNGram.checkLocal c1705M c1705S 1) c1705t.values = true := by
  decide +kernel
noncomputable def c1705 : VerifiedNonhalting4 := ⟨c1705M,
  GhostNGram.check_neverHalts c1705M c1705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1705t_closed)⟩
noncomputable def c1706M : Machine 4 := unpackMachine4 18421587217
noncomputable def c1706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20cf4f3d0cc83c100c03f00304c3d
noncomputable def c1706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfffc330ffcc3f00ff03330cfc3
noncomputable def c1706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1706tl c1706tr
noncomputable def c1706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1706t⟩
theorem c1706tl_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tl.values = true := by
  decide +kernel
theorem c1706tr_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706tr.values = true := by
  decide +kernel
theorem c1706t_closed : every (GhostNGram.checkLocal c1706M c1706S 1) c1706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1706tl c1706tr (by decide +kernel) c1706tl_closed c1706tr_closed
noncomputable def c1706 : VerifiedNonhalting4 := ⟨c1706M,
  GhostNGram.check_neverHalts c1706M c1706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1706t_closed)⟩
noncomputable def c1707M : Machine 4 := unpackMachine4 1803843217
noncomputable def c1707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c830e330ccc100c30300304332
noncomputable def c1707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1707t⟩
theorem c1707t_closed : every (GhostNGram.checkLocal c1707M c1707S 1) c1707t.values = true := by
  decide +kernel
noncomputable def c1707 : VerifiedNonhalting4 := ⟨c1707M,
  GhostNGram.check_neverHalts c1707M c1707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1707t_closed)⟩
noncomputable def c1708M : Machine 4 := unpackMachine4 3083843217
noncomputable def c1708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3203c8c320ccb332c30403200c30010307032
noncomputable def c1708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3303cc03f00ccc30c3b30e003b00e3038f0e
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1708t⟩
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tl.values = true := by
  decide +kernel
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708tr.values = true := by
  decide +kernel
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 1) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 14603859217
noncomputable def c1709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc8ccd00cb03203070c100c3c30000700d
noncomputable def c1709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc330fcf0e300ccc3c03830e03cb0f2003b30e
noncomputable def c1709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1709tl c1709tr
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1709t⟩
theorem c1709tl_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tl.values = true := by
  decide +kernel
theorem c1709tr_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709tr.values = true := by
  decide +kernel
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1709tl c1709tr (by decide +kernel) c1709tl_closed c1709tr_closed
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 14603867217
noncomputable def c1710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8332ccc8f32c304ccd00c3c300304032
noncomputable def c1710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f300ccc3f30f30e003b00e0c38f0e
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1710t⟩
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tl.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tr.values = true := by
  decide +kernel
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 14603875217
noncomputable def c1711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccb0cd333433203070c100c0c30f0c00cd
noncomputable def c1711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffcc300ff03fcc38f0e03cb0f20c38cc3
noncomputable def c1711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1711tl c1711tr
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1711t⟩
theorem c1711tl_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tl.values = true := by
  decide +kernel
theorem c1711tr_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711tr.values = true := by
  decide +kernel
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1711tl c1711tr (by decide +kernel) c1711tl_closed c1711tr_closed
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 14603899217
noncomputable def c1712tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x8007875d042001e1d740080f0e94104203c3a5061080f0e941042e000f09610b8003c250000000060217480001800000000c8040000f0e941
noncomputable def c1712tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1080078bb2842001e2ec81080f0ebaa84203c3aeaa1080003bb20001872a0780080003baa00000190e0800061d2382000001aa0780080f0ebaa
noncomputable def c1712tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269890709341) c1712tll c1712tlr
noncomputable def c1712trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x80f0c85e04203c3217a10861ca856042001b217a108006c85e0001872a15800861ca8560021874ab0810861d2ac28421874ab0810861ca856
noncomputable def c1712trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x842e000d98c00a8f0e54b042a3c3952e10a8f0e54b042e01e18ee10b807863b042e000123e10b800048f000e000d44c0038f0e54b
noncomputable def c1712tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2269905995870) c1712trl c1712trr
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 102574786) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf03c380018000), (unpackWindows 6 3 5 0x210b8217842008400080000), c1712t⟩
theorem c1712tll_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tll.values = true := by
  decide +kernel
theorem c1712tlr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tlr.values = true := by
  decide +kernel
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269890709341) c1712tll c1712tlr (by decide +kernel) c1712tll_closed c1712tlr_closed
theorem c1712trl_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712trl.values = true := by
  decide +kernel
theorem c1712trr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712trr.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2269905995870) c1712trl c1712trr (by decide +kernel) c1712trl_closed c1712trr_closed
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 2) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 102574786) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 14603907217
noncomputable def c1713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c830e330cccd00c3c300304332
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1713t⟩
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 1) c1713t.values = true := by
  decide +kernel
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 14603939217
noncomputable def c1714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf320cc8032c0cb33233f70c1f0f7c0100c3c300307cfd
noncomputable def c1714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc330fcc033c3bf0e330fc0e0c3b00ec3c800e303b30e
noncomputable def c1714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1714tl c1714tr
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1714t⟩
theorem c1714tl_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tl.values = true := by
  decide +kernel
theorem c1714tr_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714tr.values = true := by
  decide +kernel
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1714tl c1714tr (by decide +kernel) c1714tl_closed c1714tr_closed
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 14603947217
noncomputable def c1715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32c0c8332ccc8cfdf3f40c100c3c30c304032
noncomputable def c1715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30cc3ffc38c03330c30ecc3b00ec3c800ef038f0e
noncomputable def c1715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1715tl c1715tr
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1715t⟩
theorem c1715tl_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tl.values = true := by
  decide +kernel
theorem c1715tr_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715tr.values = true := by
  decide +kernel
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1715tl c1715tr (by decide +kernel) c1715tl_closed c1715tr_closed
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 14603955217
noncomputable def c1716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fc0f20c38cc333f7cfd00c3c300304332
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1716t⟩
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 1) c1716t.values = true := by
  decide +kernel
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 14603987217
noncomputable def c1717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cc3f0f3830e0338c0303c80320cc80c100c3c3033f400e
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1717t⟩
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 1) c1717t.values = true := by
  decide +kernel
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 15883843217
noncomputable def c1718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8332ccc8f32c30403200c3c010307032
noncomputable def c1718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc03330fcc30c3b30e003b00e3038f0e
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1718t⟩
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tl.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tr.values = true := by
  decide +kernel
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 549451277
noncomputable def c1719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300ccc300f80320cc833e03340cc0304cf000c0c3000303cd
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1719t⟩
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  decide +kernel
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 549451477
noncomputable def c1720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf373cd03070c1333703c03f0cf000c3c30f3c30fc
noncomputable def c1720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc3f30f33e3cfbc033cc8c3e30c8332ccc833e
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1720t⟩
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tl.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720tr.values = true := by
  decide +kernel
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 1) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 549467257
noncomputable def c1721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcd0f373cdc3370c10334ccdc007cf03033c3000c0c3033c00c1
noncomputable def c1721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3c3f8f3e03fbc030cfb03e30f8f320ccb33200fb33e
noncomputable def c1721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1721tl c1721tr
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1721t⟩
theorem c1721tl_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tl.values = true := by
  decide +kernel
theorem c1721tr_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721tr.values = true := by
  decide +kernel
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1721tl c1721tr (by decide +kernel) c1721tl_closed c1721tr_closed
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 549467277
noncomputable def c1722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c83cd03370cdcf34c0c0304cf000c0c30f3c30c1
noncomputable def c1722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fcc303fb0fe300c33eccf803eccc8f32c0f8f3e
noncomputable def c1722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1722tl c1722tr
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1722t⟩
theorem c1722tl_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tl.values = true := by
  decide +kernel
theorem c1722tr_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722tr.values = true := by
  decide +kernel
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1722tl c1722tr (by decide +kernel) c1722tl_closed c1722tr_closed
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 549467297
noncomputable def c1723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc32cf34fcd33340cdc3343cd0307cf03033c3000c0c3033c30c1
noncomputable def c1723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3c00c0fec3fbc03ccf8c3e0cf803eccc8f32c0f8f3e
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1723t⟩
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tl.values = true := by
  decide +kernel
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tr.values = true := by
  decide +kernel
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 549467357
noncomputable def c1724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc303f8c0300f80320cc833e03340c10034cf000c0c3030303cd
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1724t⟩
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  decide +kernel
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 549467457
noncomputable def c1725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf373cdc3370c10334ccdf007cf030f3c3000c0c3033c00c1
noncomputable def c1725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30c0feccf8f3ec3fb03e30f8f320ccb33200f833e
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1725t⟩
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tl.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tr.values = true := by
  decide +kernel
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 549467477
noncomputable def c1726tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c3c0304cf000c0c30f0c3cf0
noncomputable def c1726tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8fcdff343cdc334ccdf3373cd
noncomputable def c1726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1726tll c1726tlr
noncomputable def c1726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30fc03330c0fe3cfbf3ec3f833e30fbc3e00fb3323ccbf32c0fb33e
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1726t⟩
theorem c1726tll_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tll.values = true := by
  decide +kernel
theorem c1726tlr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tlr.values = true := by
  decide +kernel
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1726tll c1726tlr (by decide +kernel) c1726tll_closed c1726tlr_closed
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726tr.values = true := by
  decide +kernel
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 1) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 549467497
noncomputable def c1727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf34fcd33340cdc3343cd0307cf030f3c3000c0c3033c30c1
noncomputable def c1727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f30f0fe3cf80fef00cc3e0cf803eccc8f32c0fb33e
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1727t⟩
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tl.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tr.values = true := by
  decide +kernel
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 4389475217
noncomputable def c1728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0cf300c03e0cf8cc300c80cd0f34cf000c0c300304332
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1728t⟩
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 1) c1728t.values = true := by
  decide +kernel
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 17189475217
noncomputable def c1729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c83320f373cd3f340c1c304cf000c3c30f3c0ccd
noncomputable def c1729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fccc3f30f03fccf8f3e3cc8c3e0cfbc03
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1729t⟩
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tl.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tr.values = true := by
  decide +kernel
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 549531277
noncomputable def c1730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff4ffdc3f70c103f43fdf330c0c3330cf000c0c30f3c00c1
noncomputable def c1730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc3fcfb33e3cf8c03c0fbf3200fb332c0c83323cc833e
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1730t⟩
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tl.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tr.values = true := by
  decide +kernel
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 549531477
noncomputable def c1731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330c33ef00cc3ef0c8332f0fbcfd0304cfdf0f0030f0c0cf033f03fd
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1731t⟩
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  decide +kernel
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 549547257
noncomputable def c1732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0304cfdf3f7c0c00c3c3033c3001
noncomputable def c1732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330ccfef00fc3ef0c833230f833e
noncomputable def c1732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1732tl c1732tr
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1732t⟩
theorem c1732tl_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tl.values = true := by
  decide +kernel
theorem c1732tr_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tr.values = true := by
  decide +kernel
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1732tl c1732tr (by decide +kernel) c1732tl_closed c1732tr_closed
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 549547277
noncomputable def c1733tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307c0c0304cf000c0c30f0c3cf0
noncomputable def c1733tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ffdfff43fdc3f4cfdf3f73fd
noncomputable def c1733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1733tll c1733tlr
noncomputable def c1733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30cc03330ccfe3cfbf3ef3f833e30fbc3e00fb3323ccbf32c0fb33e
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1733t⟩
theorem c1733tll_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tll.values = true := by
  decide +kernel
theorem c1733tlr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tlr.values = true := by
  decide +kernel
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1733tll c1733tlr (by decide +kernel) c1733tll_closed c1733tlr_closed
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tr.values = true := by
  decide +kernel
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 549547297
noncomputable def c1734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233f7cfd0ff7c0c00c3c3033c00c1
noncomputable def c1734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330f003f00c33e0cc8c3ef0f8cfe
noncomputable def c1734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1734tl c1734tr
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1734t⟩
theorem c1734tl_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tl.values = true := by
  decide +kernel
theorem c1734tr_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tr.values = true := by
  decide +kernel
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1734tl c1734tr (by decide +kernel) c1734tl_closed c1734tr_closed
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 549547357
noncomputable def c1735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f7c0c00c3c3033c00c1
noncomputable def c1735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330ccfef00fc3ef0c833230f833e
noncomputable def c1735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1735tl c1735tr
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1735t⟩
theorem c1735tl_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tl.values = true := by
  decide +kernel
theorem c1735tr_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735tr.values = true := by
  decide +kernel
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1735tl c1735tr (by decide +kernel) c1735tl_closed c1735tr_closed
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 549547457
noncomputable def c1736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc30cf8cfe30f83fd0ccbc3e33f7c010304cf000c3c30f0f3cfd
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1736t⟩
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  decide +kernel
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 549547477
noncomputable def c1737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x330ccfef00fc3e0cc8c3e0cf83fd33f7cfdf0f0030f0c0cf00307c32
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1737t⟩
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  decide +kernel
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 549547497
noncomputable def c1738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcc333fbc03f0f833230f833ef3f40c133f4cf000c3c30f0f03fd
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1738t⟩
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 1) c1738t.values = true := by
  decide +kernel
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 4389555217
noncomputable def c1739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c83323ff43fdcff7ffd03f40c1c304cf000c0c30f3c30fd
noncomputable def c1739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff30cc03330cc0f3cf833eccf803e3ccbf32c0fbf3e
noncomputable def c1739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1739tl c1739tr
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1739t⟩
theorem c1739tl_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tl.values = true := by
  decide +kernel
theorem c1739tr_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739tr.values = true := by
  decide +kernel
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1739tl c1739tr (by decide +kernel) c1739tl_closed c1739tr_closed
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 17189555217
noncomputable def c1740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33fccc3f0fc33e30fbc3ef00fc32f3f43fd0304030f0c0cf033f4332
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1740t⟩
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  decide +kernel
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 5669587217
noncomputable def c1741tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc8c3fdf0ff403fd303f7c0fdc0ff400fd0030700c10c3c000300c0c33030cc3c300fd
noncomputable def c1741tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fcbf3f203fcb33f2f0fc833f23cfcb03f2f0cc803f2c0cc8c032f00c8033230cc8c3f2
noncomputable def c1741tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1741tll c1741tlr
noncomputable def c1741trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00c0003c000cc33e00cfb033ef0cf8c03e000fb003e3ffcbcff20ffcb3ff2fffcbc03e
noncomputable def c1741trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cffc33f30cf3c33c33cff033fc00f3033f000f0c30f30c33003c30cf
noncomputable def c1741tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c1741trl c1741trr
noncomputable def c1741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1741tl c1741tr
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1741t⟩
theorem c1741tll_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tll.values = true := by
  decide +kernel
theorem c1741tlr_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tlr.values = true := by
  decide +kernel
theorem c1741tl_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1741tll c1741tlr (by decide +kernel) c1741tll_closed c1741tlr_closed
theorem c1741trl_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741trl.values = true := by
  decide +kernel
theorem c1741trr_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741trr.values = true := by
  decide +kernel
theorem c1741tr_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c1741trl c1741trr (by decide +kernel) c1741trl_closed c1741trr_closed
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 2) c1741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1741tl c1741tr (by decide +kernel) c1741tl_closed c1741tr_closed
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 1835843217
noncomputable def c1742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f03cf3ef3c833efcfbcc10cc80c100c30303304cf2
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1742t⟩
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  decide +kernel
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 3115843217
noncomputable def c1743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f03c33e30fbc3ef00fc320cc80c100c300130c8cf2
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1743t⟩
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  decide +kernel
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 8235843337
noncomputable def c1744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f33c833e330c0c100c000c3030332
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1744t⟩
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  decide +kernel
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 8235843397
noncomputable def c1745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0cf8cc3003c33200c0c0c0304cf2
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1745t⟩
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  decide +kernel
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 8235843537
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c10f04f3c00c03f030f00fc
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33cfc33fc833e330fc0f
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 8235843597
noncomputable def c1747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0f033c33e330fc0f030433200c033030f0cf2
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1747t⟩
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  decide +kernel
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 14635859217
noncomputable def c1748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf320ccb33230c8032c0cbc3233370c1c03400100c3c300307ccd
noncomputable def c1748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f330fcc3300cf3efcfbc030cf8c3ef0f803e33cbcf2c0fb33e
noncomputable def c1748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1748tl c1748tr
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1748t⟩
theorem c1748tl_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tl.values = true := by
  decide +kernel
theorem c1748tr_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748tr.values = true := by
  decide +kernel
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1748tl c1748tr (by decide +kernel) c1748tl_closed c1748tr_closed
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 14635867217
noncomputable def c1749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccbf32f0c8332ccc8ccdf3340c100c3c30c304c32
noncomputable def c1749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30fc3ffcfbc03330c33eccf8c3ef3cb03ef0f8f3e
noncomputable def c1749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1749tl c1749tr
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1749t⟩
theorem c1749tl_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tl.values = true := by
  decide +kernel
theorem c1749tr_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749tr.values = true := by
  decide +kernel
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1749tl c1749tr (by decide +kernel) c1749tl_closed c1749tr_closed
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 14635875217
noncomputable def c1750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f323337ccd0ccb0c10337c3000c0c3003070cd
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303ff0fccc3f30c03fccf8f3e33cbcf20cfbf3e
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1750t⟩
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tl.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 14635899217
noncomputable def c1751tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xece9450001294880411a8003b258c6a000ec9400059d22010000000060235480001800000000c8040003a52201
noncomputable def c1751tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x118ba529458c63674a5140003a529450022e94a514008d9d294504623b3a5163188ece9450001674a514118d9d2945
noncomputable def c1751tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2297227589) c1751tlll c1751tllr
noncomputable def c1751tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3a44382046201d9d56318807675500000190e0a318ca529450001294a514008ca529450463294a5140088076755
noncomputable def c1751tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8c62000eac8008ba52aaa0023294aaa80088003aaa000001aa2780003a4a89e0001292a278008d9d2aaa
noncomputable def c1751tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77874050) c1751tlrl c1751tlrr
noncomputable def c1751tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411819510085) c1751tll c1751tlr
noncomputable def c1751trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x118806c8d60463294aaca318ca52ab28c6201daac8118ba52ab28c623b3aac8118d9d2ab28c63674aaca318ba52ab2
noncomputable def c1751trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x463293235a318ba4c8d600232932358008ba4c8d600236732358118d9cc8d68c636732358118ba4c8d6
noncomputable def c1751trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411758799062) c1751trll c1751trlr
noncomputable def c1751trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x231a807663b000f674944c003ba52513000f294944e31a800048f04623b3235a3188ecc8d6046a000123c0038003513
noncomputable def c1751trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8c6a000d96c11aca5264b8c6b294992c11aba5264b8c6a3b3992c11ad9d264b8c6b674992e31aba5264b
noncomputable def c1751trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75848541771) c1751trrl c1751trrr
noncomputable def c1751tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411836262614) c1751trl c1751trr
noncomputable def c1751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 75311671986) c1751tl c1751tr
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1da5293a52b3a43b380018000), (unpackWindows 6 3 5 0x231a82358c6208c40088000), c1751t⟩
theorem c1751tlll_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tlll.values = true := by
  decide +kernel
theorem c1751tllr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tllr.values = true := by
  decide +kernel
theorem c1751tll_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2297227589) c1751tlll c1751tllr (by decide +kernel) c1751tlll_closed c1751tllr_closed
theorem c1751tlrl_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tlrl.values = true := by
  decide +kernel
theorem c1751tlrr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tlrr.values = true := by
  decide +kernel
theorem c1751tlr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77874050) c1751tlrl c1751tlrr (by decide +kernel) c1751tlrl_closed c1751tlrr_closed
theorem c1751tl_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411819510085) c1751tll c1751tlr (by decide +kernel) c1751tll_closed c1751tlr_closed
theorem c1751trll_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trll.values = true := by
  decide +kernel
theorem c1751trlr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trlr.values = true := by
  decide +kernel
theorem c1751trl_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411758799062) c1751trll c1751trlr (by decide +kernel) c1751trll_closed c1751trlr_closed
theorem c1751trrl_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trrl.values = true := by
  decide +kernel
theorem c1751trrr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trrr.values = true := by
  decide +kernel
theorem c1751trr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75848541771) c1751trrl c1751trrr (by decide +kernel) c1751trrl_closed c1751trrr_closed
theorem c1751tr_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411836262614) c1751trl c1751trr (by decide +kernel) c1751trl_closed c1751trr_closed
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 75311671986) c1751tl c1751tr (by decide +kernel) c1751tl_closed c1751tr_closed
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 14635907217
noncomputable def c1752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc3f0fcf3ef3c833efcfbccd0cc80c100c3c303334cf2
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1752t⟩
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  decide +kernel
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 14635939217
noncomputable def c1753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc03330fc3e33c8c3e0cfbc3233f7cfd0304030f0c3c01f0f4332
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1753t⟩
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  decide +kernel
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 14635947217
noncomputable def c1754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fc3f0cf8c3ef0fbc030ccbcfdf0c80c100c3c3033f4cf2
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1754t⟩
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  decide +kernel
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 14635955217
noncomputable def c1755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf20cf8cc333f7cfd00c3c300304332
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1755t⟩
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  decide +kernel
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 14635987217
noncomputable def c1756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ef0c833233c8cfd00c3c300307cfd
noncomputable def c1756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffffbc03330c3fe0cf8cfef3f8ffe
noncomputable def c1756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1756tl c1756tr
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1756t⟩
theorem c1756tl_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tl.values = true := by
  decide +kernel
theorem c1756tr_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756tr.values = true := by
  decide +kernel
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1756tl c1756tr (by decide +kernel) c1756tl_closed c1756tr_closed
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 15915843217
noncomputable def c1757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330fc3ff0f833ef00c33233c80c100c3c01f0c8c3e
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1757t⟩
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  decide +kernel
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 21035843337
noncomputable def c1758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33e330fc3f030433200c030c3330cf2
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1758t⟩
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 1) c1758t.values = true := by
  decide +kernel
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 21035843397
noncomputable def c1759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c83c10cc8fcc00c00f033300c1
noncomputable def c1759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3f0cf8cc33f0c33f
noncomputable def c1759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1759tl c1759tr
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1759t⟩
theorem c1759tl_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tl.values = true := by
  decide +kernel
theorem c1759tr_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759tr.values = true := by
  decide +kernel
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1759tl c1759tr (by decide +kernel) c1759tl_closed c1759tr_closed
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 21035843537
noncomputable def c1760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fccc33fc833e3f0c33203043c10ff00300fc0cfc3ff0cf2
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1760t⟩
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  decide +kernel
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 21035843597
noncomputable def c1761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0ffcfc30cf8cc3f0fccf20f043323ff00300fc0cfc0304ff2
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1761t⟩
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 1) c1761t.values = true := by
  decide +kernel
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 1851843217
noncomputable def c1762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0f3f0cc0f0cf833203c8cc333073f0030733000c3030c3c0fc1
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1762t⟩
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  decide +kernel
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 3131851217
noncomputable def c1763tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc8cf0d00cc8c00d30f04cfc130c34c0c1c3fc000c1c33c00030c00c300f0c0fc0ccc1
noncomputable def c1763tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33c3f0f0c33cffc33f30cf3c30cc3cf0c3033f830c30ccf80cf200fc8033e0fcf83cc3
noncomputable def c1763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16178) c1763tl c1763tr
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1763t⟩
theorem c1763tl_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763tl.values = true := by
  decide +kernel
theorem c1763tr_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763tr.values = true := by
  decide +kernel
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 2) c1763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16178) c1763tl c1763tr (by decide +kernel) c1763tl_closed c1763tr_closed
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 3131891217
noncomputable def c1764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3323cc80cdc03730d30cb301030433000c0c30c0070c1
noncomputable def c1764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3cccf330fcc3303c0fef00c33e0fc8c3e3cfbf03
noncomputable def c1764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1764tl c1764tr
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1764t⟩
theorem c1764tl_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tl.values = true := by
  decide +kernel
theorem c1764tr_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764tr.values = true := by
  decide +kernel
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1764tl c1764tr (by decide +kernel) c1764tl_closed c1764tr_closed
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 3131971217
noncomputable def c1765tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3073010304ff000c0cf00fc3001
noncomputable def c1765tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccb3fd30cb0fdcf0703dccf43fd
noncomputable def c1765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1765tll c1765tlr
noncomputable def c1765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cf0f333ffc3f30cfc3303ff0303fbc030cf80f20fc8c3e3cf8cc3
noncomputable def c1765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1765tl c1765tr
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1765t⟩
theorem c1765tll_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tll.values = true := by
  decide +kernel
theorem c1765tlr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tlr.values = true := by
  decide +kernel
theorem c1765tl_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1765tll c1765tlr (by decide +kernel) c1765tll_closed c1765tlr_closed
theorem c1765tr_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765tr.values = true := by
  decide +kernel
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1765tl c1765tr (by decide +kernel) c1765tl_closed c1765tr_closed
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 14651859217
noncomputable def c1766tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc337c0cd0c337c00dc0034c00d3033400c10000700013c3c000303c0c3f030fc3c300c1
noncomputable def c1766tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c800f2c03c8c33200ccb0332f0cc8c032000cb00323cf37f0cd0cf3733cdfcf37c032
noncomputable def c1766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1766tll c1766tlr
noncomputable def c1766trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf00fb003e300fbfcf2cf3c8fcf2000fbccf2c33c8ccf2fc3c830f2cc3c8f0f2033c83cf2
noncomputable def c1766trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f33fcccfcf33ffc0ff303f3c0fc333fcc30f30030c30fc33ec0cf8c33e0c00c303f
noncomputable def c1766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 830) c1766trl c1766trr
noncomputable def c1766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1766tl c1766tr
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1766t⟩
theorem c1766tll_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tll.values = true := by
  decide +kernel
theorem c1766tlr_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tlr.values = true := by
  decide +kernel
theorem c1766tl_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1766tll c1766tlr (by decide +kernel) c1766tll_closed c1766tlr_closed
theorem c1766trl_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766trl.values = true := by
  decide +kernel
theorem c1766trr_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766trr.values = true := by
  decide +kernel
theorem c1766tr_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 830) c1766trl c1766trr (by decide +kernel) c1766trl_closed c1766trr_closed
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 2) c1766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1766tl c1766tr (by decide +kernel) c1766tl_closed c1766tr_closed
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 14651899217
noncomputable def c1767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f340c10c34ccdf3c3ff000c3c30fcc0001
noncomputable def c1767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfccc33f0cc3f0cf8c030cc80f200f8f03
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1767t⟩
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tl.values = true := by
  decide +kernel
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767tr.values = true := by
  decide +kernel
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 1) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 14651907217
noncomputable def c1768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f3f0cc3f0cf833203c8cc33337ff00307f3000c3c30f3c0fcd
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1768t⟩
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  decide +kernel
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 14651915217
noncomputable def c1769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f340320304ccd0f37cf03fc3f3000c3c3033c3ff0
noncomputable def c1769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f3cfccc33f0cc3f300c30303c803e0cf8f03
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1769t⟩
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tl.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tr.values = true := by
  decide +kernel
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 14651979217
noncomputable def c1770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40c10f07cf000c3c30fcc3ff0
noncomputable def c1770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcfc330fc33e3ff433203c8cc3
noncomputable def c1770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1770tl c1770tr
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1770t⟩
theorem c1770tl_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tl.values = true := by
  decide +kernel
theorem c1770tr_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770tr.values = true := by
  decide +kernel
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1770tl c1770tr (by decide +kernel) c1770tl_closed c1770tr_closed
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 15931851217
noncomputable def c1771tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00d3cc34f3c13c304fcc13ff07c3f0f3fc3c0f0000c3c030f33c000c1
noncomputable def c1771tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ff0f3fc333f0c30c3cc30fcfc333e0fcf803f200cc80cf200cf80cfe
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1771t⟩
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771tl.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771tr.values = true := by
  decide +kernel
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 2) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 4418243217
noncomputable def c1772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf20ccb3323cc803200c00c1c307032
noncomputable def c1772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f303c30fcc3c00f300ccc3f30f00f
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1772t⟩
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  decide +kernel
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 14664667217
noncomputable def c1773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfccc300fc0ce0cc800e300c3cd00340cd000403030c0cf00304032
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1773t⟩
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  decide +kernel
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 14667867217
noncomputable def c1774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f300c00e0338cc300c80cd0f34cf000c0c300304332
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1774t⟩
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  decide +kernel
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 14671067217
noncomputable def c1775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfc00300380ce330c0cd0f34cf000c0c300304332
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1775t⟩
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  decide +kernel
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 14696667217
noncomputable def c1776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f370320f340cdc3373cdc304c010304cf000c0c30f3c0c0d
noncomputable def c1776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccfcf3fc0ffcc300fc33f300c0fec3f803eccc8f32c0f8cc3
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1776t⟩
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tl.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tr.values = true := by
  decide +kernel
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 14699867217
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33230cbc323f343cdcf37fcd33340c1c304cf000c3c30f3c3ccd
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0ffcc330fc33ff00c0fec3fb03e3ccbf3230f8cc3
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 14703067217
noncomputable def c1778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f343320f370cd33373cdc307cf00307c3000c0c3033c00cd
noncomputable def c1778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccfcf3f30fc03fc0fc33f330f0fe300f03e3cc803e03fbcc3
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1778t⟩
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tl.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tr.values = true := by
  decide +kernel
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 14658275277
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcdc0c83cd03370cdcf34c0c0304cf000c0c30f3c30c1
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff0cff33f3cffcc300fcc03ccc8f32330f03f
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 1) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 14658275477
noncomputable def c1780tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304c3c0304cf000c0c30f0c3cf0
noncomputable def c1780tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c8fcdff343cdc334ccdf3373cd
noncomputable def c1780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c1780tll c1780tlr
noncomputable def c1780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3fff3f03ff33ff0fc33f3cff03ff30c03ff00f3323ccbf32330cc3f
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1780t⟩
theorem c1780tll_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tll.values = true := by
  decide +kernel
theorem c1780tlr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tlr.values = true := by
  decide +kernel
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c1780tll c1780tlr (by decide +kernel) c1780tll_closed c1780tlr_closed
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  decide +kernel
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 14658331237
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fd3ff40c1c3043fdc030ccc00c0cf0f3c3ccc
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc33fccfcf3ffcc8cc30ccb3323ccbcc3
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 14667939217
noncomputable def c1782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff43fdcff4cfd03f70fdf3f4c3d03070c1f3c003030c0cf0f007c3d
noncomputable def c1782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cff03ff30c03f0cfcc03303bc0e3ccb0320ccb332fcc8cc3
noncomputable def c1782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1782tl c1782tr
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1782t⟩
theorem c1782tl_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tl.values = true := by
  decide +kernel
theorem c1782tr_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tr.values = true := by
  decide +kernel
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1782tl c1782tr (by decide +kernel) c1782tl_closed c1782tr_closed
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 14699939217
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f7c0100c3c3033c00c1
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcc3ff0ffc030cc8c3ef0f8cc3
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 1) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
noncomputable def c1784M : Machine 4 := unpackMachine4 14664747217
noncomputable def c1784tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cbffd30cb3fdf3f43fd3ff703d03070c1f3c0030f0c0cf0c004cfd
noncomputable def c1784tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0ffcc330fc33ff00cccef33bf32ccc8f32f038cc3
noncomputable def c1784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1784tl c1784tr
noncomputable def c1784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1784t⟩
theorem c1784tl_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tl.values = true := by
  decide +kernel
theorem c1784tr_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784tr.values = true := by
  decide +kernel
theorem c1784t_closed : every (GhostNGram.checkLocal c1784M c1784S 1) c1784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1784tl c1784tr (by decide +kernel) c1784tl_closed c1784tr_closed
noncomputable def c1784 : VerifiedNonhalting4 := ⟨c1784M,
  GhostNGram.check_neverHalts c1784M c1784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1784t_closed)⟩
noncomputable def c1785M : Machine 4 := unpackMachine4 14667947217
noncomputable def c1785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33200cb0323ff43fdcff7ffd03f40c1c304cf000c0c30f3c30fd
noncomputable def c1785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3fc0ffcc300fc33f300cccef33b00e3ccbf323038cc3
noncomputable def c1785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1785tl c1785tr
noncomputable def c1785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1785t⟩
theorem c1785tl_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tl.values = true := by
  decide +kernel
theorem c1785tr_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785tr.values = true := by
  decide +kernel
theorem c1785t_closed : every (GhostNGram.checkLocal c1785M c1785S 1) c1785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1785tl c1785tr (by decide +kernel) c1785tl_closed c1785tr_closed
noncomputable def c1785 : VerifiedNonhalting4 := ⟨c1785M,
  GhostNGram.check_neverHalts c1785M c1785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1785t_closed)⟩
noncomputable def c1786M : Machine 4 := unpackMachine4 14671147217
noncomputable def c1786tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f4cf000c0c30f0c3cf0
noncomputable def c1786tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332ccc8ffdf3f43fdcff7ffd
noncomputable def c1786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1786tll c1786tlr
noncomputable def c1786trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330cc03f00fcce303bc0e333b003
noncomputable def c1786trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3f00ff03f30fc33f
noncomputable def c1786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15555) c1786trl c1786trr
noncomputable def c1786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1786tl c1786tr
noncomputable def c1786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1786t⟩
theorem c1786tll_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tll.values = true := by
  decide +kernel
theorem c1786tlr_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tlr.values = true := by
  decide +kernel
theorem c1786tl_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1786tll c1786tlr (by decide +kernel) c1786tll_closed c1786tlr_closed
theorem c1786trl_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786trl.values = true := by
  decide +kernel
theorem c1786trr_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786trr.values = true := by
  decide +kernel
theorem c1786tr_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15555) c1786trl c1786trr (by decide +kernel) c1786trl_closed c1786trr_closed
theorem c1786t_closed : every (GhostNGram.checkLocal c1786M c1786S 1) c1786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1786tl c1786tr (by decide +kernel) c1786tl_closed c1786tr_closed
noncomputable def c1786 : VerifiedNonhalting4 := ⟨c1786M,
  GhostNGram.check_neverHalts c1786M c1786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1786t_closed)⟩
noncomputable def c1787M : Machine 4 := unpackMachine4 14680747217
noncomputable def c1787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff433d33f7cfd0304c3d00c3c3033c3c3d
noncomputable def c1787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330cc3ff0fccce0cc8cf2f03bc03
noncomputable def c1787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1787tl c1787tr
noncomputable def c1787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1787t⟩
theorem c1787tl_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tl.values = true := by
  decide +kernel
theorem c1787tr_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787tr.values = true := by
  decide +kernel
theorem c1787t_closed : every (GhostNGram.checkLocal c1787M c1787S 1) c1787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1787tl c1787tr (by decide +kernel) c1787tl_closed c1787tr_closed
noncomputable def c1787 : VerifiedNonhalting4 := ⟨c1787M,
  GhostNGram.check_neverHalts c1787M c1787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1787t_closed)⟩
noncomputable def c1788M : Machine 4 := unpackMachine4 14696747217
noncomputable def c1788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f7c0100c3c3033c00c1
noncomputable def c1788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f330cc3ff0fccfe0cc8c3ef0fbc03
noncomputable def c1788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1788tl c1788tr
noncomputable def c1788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1788t⟩
theorem c1788tl_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tl.values = true := by
  decide +kernel
theorem c1788tr_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788tr.values = true := by
  decide +kernel
theorem c1788t_closed : every (GhostNGram.checkLocal c1788M c1788S 1) c1788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1788tl c1788tr (by decide +kernel) c1788tl_closed c1788tr_closed
noncomputable def c1788 : VerifiedNonhalting4 := ⟨c1788M,
  GhostNGram.check_neverHalts c1788M c1788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1788t_closed)⟩
noncomputable def c1789M : Machine 4 := unpackMachine4 14699947217
noncomputable def c1789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfcc3ff0ffc03f0f8cfe330fc32f3f43fd0304030f0c0cf033f4332
noncomputable def c1789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1789t⟩
theorem c1789t_closed : every (GhostNGram.checkLocal c1789M c1789S 1) c1789t.values = true := by
  decide +kernel
noncomputable def c1789 : VerifiedNonhalting4 := ⟨c1789M,
  GhostNGram.check_neverHalts c1789M c1789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1789t_closed)⟩
noncomputable def c1790M : Machine 4 := unpackMachine4 14703147217
noncomputable def c1790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f30ffc3ff00fc3e33f8cc30ff4cfdf3f4cf000c3c300304332
noncomputable def c1790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1790t⟩
theorem c1790t_closed : every (GhostNGram.checkLocal c1790M c1790S 1) c1790t.values = true := by
  decide +kernel
noncomputable def c1790 : VerifiedNonhalting4 := ⟨c1790M,
  GhostNGram.check_neverHalts c1790M c1790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1790t_closed)⟩
noncomputable def c1791M : Machine 4 := unpackMachine4 14658355277
noncomputable def c1791tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307c0c0304cf000c0c30f0c3cf0
noncomputable def c1791tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8ffdfff43fdc3f4cfdf3f73fd
noncomputable def c1791tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1791tll c1791tlr
noncomputable def c1791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fff3f33ff33ff0fc33f3cff03ff30c03f300f3323ccbf32330cc3f
noncomputable def c1791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c1791tl c1791tr
noncomputable def c1791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1791t⟩
theorem c1791tll_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tll.values = true := by
  decide +kernel
theorem c1791tlr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tlr.values = true := by
  decide +kernel
theorem c1791tl_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1791tll c1791tlr (by decide +kernel) c1791tll_closed c1791tlr_closed
theorem c1791tr_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791tr.values = true := by
  decide +kernel
theorem c1791t_closed : every (GhostNGram.checkLocal c1791M c1791S 1) c1791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c1791tl c1791tr (by decide +kernel) c1791tl_closed c1791tr_closed
noncomputable def c1791 : VerifiedNonhalting4 := ⟨c1791M,
  GhostNGram.check_neverHalts c1791M c1791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1791t_closed)⟩
noncomputable def c1792M : Machine 4 := unpackMachine4 14658355337
noncomputable def c1792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f33fc3fd0cc8cc33033c0c00c0cf000300c1
noncomputable def c1792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1792t⟩
theorem c1792t_closed : every (GhostNGram.checkLocal c1792M c1792S 1) c1792t.values = true := by
  decide +kernel
noncomputable def c1792 : VerifiedNonhalting4 := ⟨c1792M,
  GhostNGram.check_neverHalts c1792M c1792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1792t_closed)⟩
noncomputable def c1793M : Machine 4 := unpackMachine4 14658355477
noncomputable def c1793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ffc3f0cfccc30ccbc0330fc3fd33f7cfdf0f0030f0c0cf00307c32
noncomputable def c1793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1793t⟩
theorem c1793t_closed : every (GhostNGram.checkLocal c1793M c1793S 1) c1793t.values = true := by
  decide +kernel
noncomputable def c1793 : VerifiedNonhalting4 := ⟨c1793M,
  GhostNGram.check_neverHalts c1793M c1793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1793t_closed)⟩
noncomputable def c1794M : Machine 4 := unpackMachine4 14658355537
noncomputable def c1794tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff0ff000c0cf00fc3c3c
noncomputable def c1794tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3f0c33f33fc33203043c10ff4cc3
noncomputable def c1794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c1794tl c1794tr
noncomputable def c1794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1794t⟩
theorem c1794tl_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tl.values = true := by
  decide +kernel
theorem c1794tr_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794tr.values = true := by
  decide +kernel
theorem c1794t_closed : every (GhostNGram.checkLocal c1794M c1794S 1) c1794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c1794tl c1794tr (by decide +kernel) c1794tl_closed c1794tr_closed
noncomputable def c1794 : VerifiedNonhalting4 := ⟨c1794M,
  GhostNGram.check_neverHalts c1794M c1794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1794t_closed)⟩
noncomputable def c1795M : Machine 4 := unpackMachine4 14658387337
noncomputable def c1795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf030f0cfc3000c00c0cf03fc0c0c
noncomputable def c1795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3f0c33f33fc3f203043fd0cc8cc3
noncomputable def c1795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1795tl c1795tr
noncomputable def c1795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1795t⟩
theorem c1795tl_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tl.values = true := by
  decide +kernel
theorem c1795tr_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795tr.values = true := by
  decide +kernel
theorem c1795t_closed : every (GhostNGram.checkLocal c1795M c1795S 1) c1795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1795tl c1795tr (by decide +kernel) c1795tl_closed c1795tr_closed
noncomputable def c1795 : VerifiedNonhalting4 := ⟨c1795M,
  GhostNGram.check_neverHalts c1795M c1795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1795t_closed)⟩
noncomputable def c1796M : Machine 4 := unpackMachine4 14658387537
noncomputable def c1796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffc3fc3c3c00c0cf00fc0cfc
noncomputable def c1796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff3f0c33f33fc3f20f043fd0cc8cc3
noncomputable def c1796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1796tl c1796tr
noncomputable def c1796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1796t⟩
theorem c1796tl_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tl.values = true := by
  decide +kernel
theorem c1796tr_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796tr.values = true := by
  decide +kernel
theorem c1796t_closed : every (GhostNGram.checkLocal c1796M c1796S 1) c1796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1796tl c1796tr (by decide +kernel) c1796tl_closed c1796tr_closed
noncomputable def c1796 : VerifiedNonhalting4 := ⟨c1796M,
  GhostNGram.check_neverHalts c1796M c1796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1796t_closed)⟩
noncomputable def c1797M : Machine 4 := unpackMachine4 14658387597
noncomputable def c1797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff0cfccff330c3320fc8fc30307cfcfff0ff000c0cf0f0f03fd
noncomputable def c1797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1797t⟩
theorem c1797t_closed : every (GhostNGram.checkLocal c1797M c1797S 1) c1797t.values = true := by
  decide +kernel
noncomputable def c1797 : VerifiedNonhalting4 := ⟨c1797M,
  GhostNGram.check_neverHalts c1797M c1797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1797t_closed)⟩
noncomputable def c1798M : Machine 4 := unpackMachine4 15947843217
noncomputable def c1798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f2cccb0320cc8f32f3070c13307c0100c0c010304032
noncomputable def c1798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccfcf3f30fc03fc0fc33f330cf0e300c30ec038c0ecc3bcc3
noncomputable def c1798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1798tl c1798tr
noncomputable def c1798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1798t⟩
theorem c1798tl_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tl.values = true := by
  decide +kernel
theorem c1798tr_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798tr.values = true := by
  decide +kernel
theorem c1798t_closed : every (GhostNGram.checkLocal c1798M c1798S 1) c1798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1798tl c1798tr (by decide +kernel) c1798tl_closed c1798tr_closed
noncomputable def c1798 : VerifiedNonhalting4 := ⟨c1798M,
  GhostNGram.check_neverHalts c1798M c1798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1798t_closed)⟩
noncomputable def c1799M : Machine 4 := unpackMachine4 15979843217
noncomputable def c1799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f30ffc3ff00fc3e0cf8cc333cbc320cc80c100c3c013304c3e
noncomputable def c1799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1799t⟩
theorem c1799t_closed : every (GhostNGram.checkLocal c1799M c1799S 1) c1799t.values = true := by
  decide +kernel
noncomputable def c1799 : VerifiedNonhalting4 := ⟨c1799M,
  GhostNGram.check_neverHalts c1799M c1799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1799t_closed)⟩
noncomputable def c1800M : Machine 4 := unpackMachine4 15995851217
noncomputable def c1800tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf30d3ff04f00d3f304f0c10f304f3c100307c3f0f3fc3c0f0000c3c030f33c030c1
noncomputable def c1800tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3fc3cff0ccfc3cc300cfc3f3f033f8333e0fcf803f200cc80cf200cf830c3
noncomputable def c1800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65293) c1800tl c1800tr
noncomputable def c1800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1800t⟩
theorem c1800tl_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tl.values = true := by
  decide +kernel
theorem c1800tr_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800tr.values = true := by
  decide +kernel
theorem c1800t_closed : every (GhostNGram.checkLocal c1800M c1800S 2) c1800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65293) c1800tl c1800tr (by decide +kernel) c1800tl_closed c1800tr_closed
noncomputable def c1800 : VerifiedNonhalting4 := ⟨c1800M,
  GhostNGram.check_neverHalts c1800M c1800S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1800t_closed)⟩
noncomputable def c1801M : Machine 4 := unpackMachine4 17218243217
noncomputable def c1801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccc330ffc3f0cc8cf200c00c1f0cbc03
noncomputable def c1801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1801t⟩
theorem c1801t_closed : every (GhostNGram.checkLocal c1801M c1801S 1) c1801t.values = true := by
  decide +kernel
noncomputable def c1801 : VerifiedNonhalting4 := ⟨c1801M,
  GhostNGram.check_neverHalts c1801M c1801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1801t_closed)⟩
noncomputable def c1802M : Machine 4 := unpackMachine4 23621443257
noncomputable def c1802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80c100c800100c000c0c30301
noncomputable def c1802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcc3f0cfccc30338c033c0c03f
noncomputable def c1802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1802tl c1802tr
noncomputable def c1802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1802t⟩
theorem c1802tl_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tl.values = true := by
  decide +kernel
theorem c1802tr_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802tr.values = true := by
  decide +kernel
theorem c1802t_closed : every (GhostNGram.checkLocal c1802M c1802S 1) c1802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1802tl c1802tr (by decide +kernel) c1802tl_closed c1802tr_closed
noncomputable def c1802 : VerifiedNonhalting4 := ⟨c1802M,
  GhostNGram.check_neverHalts c1802M c1802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1802t_closed)⟩
noncomputable def c1803M : Machine 4 := unpackMachine4 23621443457
noncomputable def c1803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc10f04c013c040c10fc003c00c033003c033c
noncomputable def c1803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcfc330fc33f0c380ce0cc80f20038cc3
noncomputable def c1803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1803tl c1803tr
noncomputable def c1803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1803t⟩
theorem c1803tl_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tl.values = true := by
  decide +kernel
theorem c1803tr_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803tr.values = true := by
  decide +kernel
theorem c1803t_closed : every (GhostNGram.checkLocal c1803M c1803S 1) c1803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1803tl c1803tr (by decide +kernel) c1803tl_closed c1803tr_closed
noncomputable def c1803 : VerifiedNonhalting4 := ⟨c1803M,
  GhostNGram.check_neverHalts c1803M c1803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1803t_closed)⟩
noncomputable def c1804M : Machine 4 := unpackMachine4 23624651217
noncomputable def c1804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cfcc3f0cfccc303c80ce3f0c30d0f0400d0fc00300cc00f00304332
noncomputable def c1804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1804t⟩
theorem c1804t_closed : every (GhostNGram.checkLocal c1804M c1804S 1) c1804t.values = true := by
  decide +kernel
noncomputable def c1804 : VerifiedNonhalting4 := ⟨c1804M,
  GhostNGram.check_neverHalts c1804M c1804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1804t_closed)⟩
noncomputable def c1805M : Machine 4 := unpackMachine4 23653443257
noncomputable def c1805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203070c130cb00100c0c0c3c33301
noncomputable def c1805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3ff30cc3f0cfff0303c80fef00ccc3
noncomputable def c1805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1805tl c1805tr
noncomputable def c1805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1805t⟩
theorem c1805tl_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tl.values = true := by
  decide +kernel
theorem c1805tr_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805tr.values = true := by
  decide +kernel
theorem c1805t_closed : every (GhostNGram.checkLocal c1805M c1805S 1) c1805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1805tl c1805tr (by decide +kernel) c1805tl_closed c1805tr_closed
noncomputable def c1805 : VerifiedNonhalting4 := ⟨c1805M,
  GhostNGram.check_neverHalts c1805M c1805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1805t_closed)⟩
noncomputable def c1806M : Machine 4 := unpackMachine4 23653443277
noncomputable def c1806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cb0f233cbf32ccc8f3203cb03203070c13c300303033c0cfc30332
noncomputable def c1806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3fccfcf3ff0ff03f30fc33ff30cf03330fcfec3f8cfe300c03f
noncomputable def c1806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1806tl c1806tr
noncomputable def c1806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1806t⟩
theorem c1806tl_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tl.values = true := by
  decide +kernel
theorem c1806tr_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806tr.values = true := by
  decide +kernel
theorem c1806t_closed : every (GhostNGram.checkLocal c1806M c1806S 1) c1806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1806tl c1806tr (by decide +kernel) c1806tl_closed c1806tr_closed
noncomputable def c1806 : VerifiedNonhalting4 := ⟨c1806M,
  GhostNGram.check_neverHalts c1806M c1806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1806t_closed)⟩
noncomputable def c1807M : Machine 4 := unpackMachine4 23653443477
noncomputable def c1807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2f3cbc320ccbf323cf3f3c00c0c3cf0f00c1
noncomputable def c1807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcfcc3ff0fc33ffc0ccc333fbcfef00fcc3
noncomputable def c1807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1807tl c1807tr
noncomputable def c1807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1807t⟩
theorem c1807tl_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tl.values = true := by
  decide +kernel
theorem c1807tr_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807tr.values = true := by
  decide +kernel
theorem c1807t_closed : every (GhostNGram.checkLocal c1807M c1807S 1) c1807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1807tl c1807tr (by decide +kernel) c1807tl_closed c1807tr_closed
noncomputable def c1807 : VerifiedNonhalting4 := ⟨c1807M,
  GhostNGram.check_neverHalts c1807M c1807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1807t_closed)⟩
noncomputable def c1808M : Machine 4 := unpackMachine4 23656651217
noncomputable def c1808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d0304cc13f070f000c3030ccc33f0
noncomputable def c1808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3f0cc3f0cfc0fe0cc80f20cf8cc3
noncomputable def c1808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c1808tl c1808tr
noncomputable def c1808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1808t⟩
theorem c1808tl_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tl.values = true := by
  decide +kernel
theorem c1808tr_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808tr.values = true := by
  decide +kernel
theorem c1808t_closed : every (GhostNGram.checkLocal c1808M c1808S 1) c1808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c1808tl c1808tr (by decide +kernel) c1808tl_closed c1808tr_closed
noncomputable def c1808 : VerifiedNonhalting4 := ⟨c1808M,
  GhostNGram.check_neverHalts c1808M c1808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1808t_closed)⟩
noncomputable def c1809M : Machine 4 := unpackMachine4 709443237
noncomputable def c1809tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0333f000330f000c303003c03f0
noncomputable def c1809tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc307fcc03043cc03330ccf3333cc
noncomputable def c1809tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c1809tll c1809tlr
noncomputable def c1809trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8332ccc8fc1f3043c1cf07fc1
noncomputable def c1809trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff0e0c3b30e3c38cf3
noncomputable def c1809tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1809trl c1809trr
noncomputable def c1809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1809tl c1809tr
noncomputable def c1809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1809t⟩
theorem c1809tll_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tll.values = true := by
  decide +kernel
theorem c1809tlr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tlr.values = true := by
  decide +kernel
theorem c1809tl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c1809tll c1809tlr (by decide +kernel) c1809tll_closed c1809tlr_closed
theorem c1809trl_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809trl.values = true := by
  decide +kernel
theorem c1809trr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809trr.values = true := by
  decide +kernel
theorem c1809tr_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1809trl c1809trr (by decide +kernel) c1809trl_closed c1809trr_closed
theorem c1809t_closed : every (GhostNGram.checkLocal c1809M c1809S 1) c1809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1809tl c1809tr (by decide +kernel) c1809tl_closed c1809tr_closed
noncomputable def c1809 : VerifiedNonhalting4 := ⟨c1809M,
  GhostNGram.check_neverHalts c1809M c1809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1809t_closed)⟩
noncomputable def c1810M : Machine 4 := unpackMachine4 712643237
noncomputable def c1810t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fc38cf30c38f32fcc8f0ef3070c13307c0c00c30300304332
noncomputable def c1810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1810t⟩
theorem c1810t_closed : every (GhostNGram.checkLocal c1810M c1810S 1) c1810t.values = true := by
  decide +kernel
noncomputable def c1810 : VerifiedNonhalting4 := ⟨c1810M,
  GhostNGram.check_neverHalts c1810M c1810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1810t_closed)⟩
noncomputable def c1811M : Machine 4 := unpackMachine4 1995843237
noncomputable def c1811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbcc10ccb33203070c100c3030f030cc1
noncomputable def c1811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0ffc38cf3f3cf30e03cb0f20c38f0e
noncomputable def c1811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1811tl c1811tr
noncomputable def c1811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1811t⟩
theorem c1811tl_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tl.values = true := by
  decide +kernel
theorem c1811tr_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811tr.values = true := by
  decide +kernel
theorem c1811t_closed : every (GhostNGram.checkLocal c1811M c1811S 1) c1811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1811tl c1811tr (by decide +kernel) c1811tl_closed c1811tr_closed
noncomputable def c1811 : VerifiedNonhalting4 := ⟨c1811M,
  GhostNGram.check_neverHalts c1811M c1811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1811t_closed)⟩
noncomputable def c1812M : Machine 4 := unpackMachine4 8395843237
noncomputable def c1812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb0c13307cc1c033c0c00c303000300c1
noncomputable def c1812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303ff0e33cfcf30c3b30efcc80f2c3c8f0e
noncomputable def c1812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1812tl c1812tr
noncomputable def c1812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1812t⟩
theorem c1812tl_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tl.values = true := by
  decide +kernel
theorem c1812tr_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812tr.values = true := by
  decide +kernel
theorem c1812t_closed : every (GhostNGram.checkLocal c1812M c1812S 1) c1812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1812tl c1812tr (by decide +kernel) c1812tl_closed c1812tr_closed
noncomputable def c1812 : VerifiedNonhalting4 := ⟨c1812M,
  GhostNGram.check_neverHalts c1812M c1812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1812t_closed)⟩
noncomputable def c1813M : Machine 4 := unpackMachine4 21195843237
noncomputable def c1813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc10cc80c1c304cc1f0300cc00c303000330cc
noncomputable def c1813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf330fcf0efc38cf3c3c830e3ccbf3203cb30e
noncomputable def c1813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1813tl c1813tr
noncomputable def c1813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1813t⟩
theorem c1813tl_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tl.values = true := by
  decide +kernel
theorem c1813tr_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813tr.values = true := by
  decide +kernel
theorem c1813t_closed : every (GhostNGram.checkLocal c1813M c1813S 1) c1813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1813tl c1813tr (by decide +kernel) c1813tl_closed c1813tr_closed
noncomputable def c1813 : VerifiedNonhalting4 := ⟨c1813M,
  GhostNGram.check_neverHalts c1813M c1813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1813t_closed)⟩
noncomputable def c1814M : Machine 4 := unpackMachine4 25035843237
noncomputable def c1814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ccbf320cc8cc1f3073320304cccf33300c00c3030f0330c1
noncomputable def c1814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffffcf3f33fccc3ff3cff0e33cf30ec3c830e3c383f3
noncomputable def c1814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1814tl c1814tr
noncomputable def c1814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1814t⟩
theorem c1814tl_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tl.values = true := by
  decide +kernel
theorem c1814tr_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814tr.values = true := by
  decide +kernel
theorem c1814t_closed : every (GhostNGram.checkLocal c1814M c1814S 1) c1814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1814tl c1814tr (by decide +kernel) c1814tl_closed c1814tr_closed
noncomputable def c1814 : VerifiedNonhalting4 := ⟨c1814M,
  GhostNGram.check_neverHalts c1814M c1814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1814t_closed)⟩
noncomputable def c1815M : Machine 4 := unpackMachine4 719043237
noncomputable def c1815tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc8cc1f304332f0300c100c303030330c1
noncomputable def c1815tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf303cf0f333ccf0efcc830ecc3bf0e
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1815t⟩
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tl.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815tr.values = true := by
  decide +kernel
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 1) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 725443237
noncomputable def c1816tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0c3cc33c3f0f3fc0f00c03cc3c0f0000c3c03000cc3ccf0
noncomputable def c1816tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cc330e0fc3830f33cf04ffc100304f0c1033040332
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65292) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1816t⟩
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tl.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tr.values = true := by
  decide +kernel
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65292) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 728667237
noncomputable def c1817tlll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0fcc00f0c3c033000c3030f0c3330
noncomputable def c1817tllr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3030ccc3300ccfc3ff00033c0c
noncomputable def c1817tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1008) c1817tlll c1817tllr
noncomputable def c1817tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3004001c0073ccc333ccc0f33fcc
noncomputable def c1817tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf07cc10f070c13c07f010304cc1
noncomputable def c1817tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1817tlrl c1817tlrr
noncomputable def c1817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c1817tll c1817tlr
noncomputable def c1817trll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f34ccdf334c0dff0400dc037c0d
noncomputable def c1817trlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccb3323ccbc3200cb03230c8332
noncomputable def c1817trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c1817trll c1817trlr
noncomputable def c1817trrl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc338f0efc3830ec038c0ef03b30e
noncomputable def c1817trrr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfcf33fcff3330cfc333ccccf3
noncomputable def c1817trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1817trrl c1817trrr
noncomputable def c1817tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1817trl c1817trr
noncomputable def c1817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1817tl c1817tr
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1817t⟩
theorem c1817tlll_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tlll.values = true := by
  decide +kernel
theorem c1817tllr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tllr.values = true := by
  decide +kernel
theorem c1817tll_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1008) c1817tlll c1817tllr (by decide +kernel) c1817tlll_closed c1817tllr_closed
theorem c1817tlrl_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tlrl.values = true := by
  decide +kernel
theorem c1817tlrr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tlrr.values = true := by
  decide +kernel
theorem c1817tlr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1817tlrl c1817tlrr (by decide +kernel) c1817tlrl_closed c1817tlrr_closed
theorem c1817tl_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c1817tll c1817tlr (by decide +kernel) c1817tll_closed c1817tlr_closed
theorem c1817trll_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817trll.values = true := by
  decide +kernel
theorem c1817trlr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817trlr.values = true := by
  decide +kernel
theorem c1817trl_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c1817trll c1817trlr (by decide +kernel) c1817trll_closed c1817trlr_closed
theorem c1817trrl_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817trrl.values = true := by
  decide +kernel
theorem c1817trrr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817trrr.values = true := by
  decide +kernel
theorem c1817trr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1817trrl c1817trrr (by decide +kernel) c1817trrl_closed c1817trrr_closed
theorem c1817tr_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1817trl c1817trr (by decide +kernel) c1817trl_closed c1817trr_closed
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1817tl c1817tr (by decide +kernel) c1817tl_closed c1817tr_closed
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 728715237
noncomputable def c1818tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f0f0cc3cf30f03c3cc30000c3c0300c0c03c30
noncomputable def c1818tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cc30f00c3f033cff00f3c3c3f00cfc03ff0
noncomputable def c1818tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249072) c1818tll c1818tlr
noncomputable def c1818trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf340c0d00334f3c100304f0c13f304ffc1
noncomputable def c1818trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3cc0f330c3cc003300cc8330e0fc380333
noncomputable def c1818tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1818trl c1818trr
noncomputable def c1818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65292) c1818tl c1818tr
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1818t⟩
theorem c1818tll_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818tll.values = true := by
  decide +kernel
theorem c1818tlr_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818tlr.values = true := by
  decide +kernel
theorem c1818tl_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249072) c1818tll c1818tlr (by decide +kernel) c1818tll_closed c1818tlr_closed
theorem c1818trl_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818trl.values = true := by
  decide +kernel
theorem c1818trr_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818trr.values = true := by
  decide +kernel
theorem c1818tr_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1818trl c1818trr (by decide +kernel) c1818trl_closed c1818trr_closed
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 2) c1818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65292) c1818tl c1818tr (by decide +kernel) c1818tl_closed c1818tr_closed
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 728747237
noncomputable def c1819tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0f7f0c1030f43c3dfc03000c1000c3c0303c030f0c1
noncomputable def c1819tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cff30e0c3ccf0f3fccc8330e00cc833323ccc8f30e
noncomputable def c1819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261181) c1819tl c1819tr
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1819t⟩
theorem c1819tl_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819tl.values = true := by
  decide +kernel
theorem c1819tr_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819tr.values = true := by
  decide +kernel
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 2) c1819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261181) c1819tl c1819tr (by decide +kernel) c1819tl_closed c1819tr_closed
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 731987237
noncomputable def c1820tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3300cf033ff00fc33f000330f0fcc00f00cc0030c0c3c30ccc3cf0
noncomputable def c1820tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc1cf04fc1f3070c133043c1ff303cccf330ccfc300ccf3300c1
noncomputable def c1820tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1820tll c1820tlr
noncomputable def c1820trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ec038c0efccb3323cc800ef0cb03230cbffdf3f4ffd00c8332
noncomputable def c1820trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff3f3ccff3fccfc333ccccf3ff3b3ce3f3bf0ecc38f0e0f38c33
noncomputable def c1820tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c1820trl c1820trr
noncomputable def c1820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1820tl c1820tr
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1820t⟩
theorem c1820tll_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tll.values = true := by
  decide +kernel
theorem c1820tlr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tlr.values = true := by
  decide +kernel
theorem c1820tl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1820tll c1820tlr (by decide +kernel) c1820tll_closed c1820tlr_closed
theorem c1820trl_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820trl.values = true := by
  decide +kernel
theorem c1820trr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820trr.values = true := by
  decide +kernel
theorem c1820tr_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c1820trl c1820trr (by decide +kernel) c1820trl_closed c1820trr_closed
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1820tl c1820tr (by decide +kernel) c1820tl_closed c1820tr_closed
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 2015043237
noncomputable def c1821tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30c3fc33c3f0f3fc0f00c03cc3c0f0000c3c03000cc3ccf0
noncomputable def c1821tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303c3f0e0c3cc3cf33ff0403323c3040cc13cf04330e
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1821t⟩
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tl.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tr.values = true := by
  decide +kernel
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 4575043237
noncomputable def c1822t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f00cc8330e0c3cc00c1000c3c0303c030f0c1
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1822t⟩
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822t.values = true := by
  decide +kernel
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 8415043237
noncomputable def c1823tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f030f30cf0fc3cff03c033cf30f03c3cc30000c3c030f0cc3ccf0
noncomputable def c1823tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf30303c330e0fc3830f33cf04ffc100304f0c13f3040332
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65292) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1823t⟩
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tl.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tr.values = true := by
  decide +kernel
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65292) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 17375043237
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccbf0c100cc83332fc03000c1000c3c0303c030f0c1
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0fc0c3f0f0fcfc3f0c3ccf0f30cc38f30efcc3bf0f3
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part138
