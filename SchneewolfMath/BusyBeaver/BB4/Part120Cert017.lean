import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c1708M : Machine 4 := unpackMachine4 878617497
noncomputable def c1708tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xaaef5e3b1c5ccaaef5000785cc00215e3b1c5ccaaef5c735c9b8aaef5e4f1c9b800215c735c9b800215000785ccaaef5c4f1c9b8aaef5e3b1c9b800215c4f1c9b8bb527000001800000000000180235270000018000215e3b1c9b800215e4f1c9b8
noncomputable def c1708tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xaaeed00078e2500215e3b1c72d5dda900003c1d000001e39a811011a900003c1d0008d00078e25aaef5000789f0aaef5c735c5cc00215000789f0aaef5e4f1c5ccaaef5c4f1c5cc00215e4f1c5cc00215c735c5cc0000000003201
noncomputable def c1708tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2292521747916) c1708tlll c1708tllr
noncomputable def c1708tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x107638ec5500000c727884100000d727884100000d71d8841bd57700f1cd3500000c71d8841000001e2788410000400f1cd3500215c735c72daaef5c735c72d00215e4f1c72d00215c4f1c72daaef5c4f1c72daaef5e4f1c72d8557700f1cd35
noncomputable def c1708tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xbd57776393c55000109e393c550001076393c558557700f13c55bd57700f13c558557776393c55bd577e6b8ec5500010e6b8ec5585577e6b8ec55855779e38ec55bd5777638ec55000109e38ec55bd5779e38ec550001000f13c55
noncomputable def c1708tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2345771386596437) c1708tlrl c1708tlrr
noncomputable def c1708tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3007120877405997) c1708tll c1708tlr
noncomputable def c1708trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x42ab1e39ae5d042abd7278e5d5deabd7278e5d042abc7278e5d042ab1e278e5d5deab1e278e5d5deabc7278e5d042abd71d8e5d042abc71d8e5d5deabc71d8e5d85577e6b93c55bd5779e393c5500010e6b93c55bd577e6b93c555deabd71d8e5d
noncomputable def c1708trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x85577e6b8eae2bd577e6b8eae2bd5779e38eae2000109e38eae2855779e38eae200010e6b8eae2855777638eae2bd5770000068e000107638eae2000040000068e011a9000003825dda900000382855770000068ebd5777638eae2
noncomputable def c1708trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1652201411423837) c1708trll c1708trlr
noncomputable def c1708trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x8d000004838557700f1caeabd57700f1caeabd577e6b93ae200010e6b93ae285577e6b93ae20001000f1caea855779e393ae2bd57776393ae2000109e393ae20001076393ae28557700f13ae2bd57700f13ae28557776393ae2bd5779e393ae2
noncomputable def c1708trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x42ab1e39abf35deab1e39abf3042abd7278bf3042abc7278bf35deabc7278bf35deabd7278bf3042ab1e278bf3042abd71d8bf35deabd71d8bf3042abc71d8bf3042ab00003be35deab00003be35deabc71d8bf35deab1e278bf3
noncomputable def c1708trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3007082697589891) c1708trrl c1708trrr
noncomputable def c1708tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 68735285986) c1708trl c1708trr
noncomputable def c1708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2345772057705557) c1708tl c1708tr
noncomputable def c1708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 4 5 0xc735ce4f1cc4f1ce3b1c00f1c1e39ad7278c72781e278d71d8c71d800078e6b939e3937639300f13e6b8e9e38e7638e0000300000), (unpackWindows 13 4 5 0xbd57785577aaef50021500010aaeed0008d5deab042ab5dda9011a90000400000), c1708t⟩
theorem c1708tlll_closed : every (GhostNGram.checkLocal c1708M c1708S 3) c1708tlll.values = true := by
  decide +kernel
theorem c1708tllr_closed : every (GhostNGram.checkLocal c1708M c1708S 3) c1708tllr.values = true := by
  decide +kernel
theorem c1708tll_closed : every (GhostNGram.checkLocal c1708M c1708S 3) c1708tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2292521747916) c1708tlll c1708tllr (by decide +kernel) c1708tlll_closed c1708tllr_closed
theorem c1708tlrl_closed : every (GhostNGram.checkLocal c1708M c1708S 3) c1708tlrl.values = true := by
  decide +kernel
theorem c1708tlrr_closed : every (GhostNGram.checkLocal c1708M c1708S 3) c1708tlrr.values = true := by
  decide +kernel
theorem c1708tlr_closed : every (GhostNGram.checkLocal c1708M c1708S 3) c1708tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2345771386596437) c1708tlrl c1708tlrr (by decide +kernel) c1708tlrl_closed c1708tlrr_closed
theorem c1708tl_closed : every (GhostNGram.checkLocal c1708M c1708S 3) c1708tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3007120877405997) c1708tll c1708tlr (by decide +kernel) c1708tll_closed c1708tlr_closed
theorem c1708trll_closed : every (GhostNGram.checkLocal c1708M c1708S 3) c1708trll.values = true := by
  decide +kernel
theorem c1708trlr_closed : every (GhostNGram.checkLocal c1708M c1708S 3) c1708trlr.values = true := by
  decide +kernel
theorem c1708trl_closed : every (GhostNGram.checkLocal c1708M c1708S 3) c1708trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1652201411423837) c1708trll c1708trlr (by decide +kernel) c1708trll_closed c1708trlr_closed
theorem c1708trrl_closed : every (GhostNGram.checkLocal c1708M c1708S 3) c1708trrl.values = true := by
  decide +kernel
theorem c1708trrr_closed : every (GhostNGram.checkLocal c1708M c1708S 3) c1708trrr.values = true := by
  decide +kernel
theorem c1708trr_closed : every (GhostNGram.checkLocal c1708M c1708S 3) c1708trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3007082697589891) c1708trrl c1708trrr (by decide +kernel) c1708trrl_closed c1708trrr_closed
theorem c1708tr_closed : every (GhostNGram.checkLocal c1708M c1708S 3) c1708tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 68735285986) c1708trl c1708trr (by decide +kernel) c1708trl_closed c1708trr_closed
theorem c1708t_closed : every (GhostNGram.checkLocal c1708M c1708S 3) c1708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2345772057705557) c1708tl c1708tr (by decide +kernel) c1708tl_closed c1708tr_closed
noncomputable def c1708 : VerifiedNonhalting4 := ⟨c1708M,
  GhostNGram.check_neverHalts c1708M c1708S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1708t_closed)⟩
noncomputable def c1709M : Machine 4 := unpackMachine4 878625217
noncomputable def c1709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf3fcf833e3cf8c3300fbccdf0c80c100c3c303337c3e
noncomputable def c1709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1709t⟩
theorem c1709t_closed : every (GhostNGram.checkLocal c1709M c1709S 1) c1709t.values = true := by
  decide +kernel
noncomputable def c1709 : VerifiedNonhalting4 := ⟨c1709M,
  GhostNGram.check_neverHalts c1709M c1709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1709t_closed)⟩
noncomputable def c1710M : Machine 4 := unpackMachine4 2158633217
noncomputable def c1710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc1ff043c13307cc1cf070f00307c3000c303003c30c1
noncomputable def c1710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f303c30fcc3c0fec3f803ef337c32c0f8c33
noncomputable def c1710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1710tl c1710tr
noncomputable def c1710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1710t⟩
theorem c1710tl_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tl.values = true := by
  decide +kernel
theorem c1710tr_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710tr.values = true := by
  decide +kernel
theorem c1710t_closed : every (GhostNGram.checkLocal c1710M c1710S 1) c1710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1710tl c1710tr (by decide +kernel) c1710tl_closed c1710tr_closed
noncomputable def c1710 : VerifiedNonhalting4 := ⟨c1710M,
  GhostNGram.check_neverHalts c1710M c1710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1710t_closed)⟩
noncomputable def c1711M : Machine 4 := unpackMachine4 3438633217
noncomputable def c1711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f00f8c33cc3cccdf3340c100c3c30c307c32
noncomputable def c1711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1711t⟩
theorem c1711t_closed : every (GhostNGram.checkLocal c1711M c1711S 1) c1711t.values = true := by
  decide +kernel
noncomputable def c1711 : VerifiedNonhalting4 := ⟨c1711M,
  GhostNGram.check_neverHalts c1711M c1711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1711t_closed)⟩
noncomputable def c1712M : Machine 4 := unpackMachine4 5998633217
noncomputable def c1712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfbccdf0cb0c100c3c300304ccd
noncomputable def c1712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3f30f3c3f0f330cfc3303cc30f
noncomputable def c1712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1712tl c1712tr
noncomputable def c1712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1712t⟩
theorem c1712tl_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tl.values = true := by
  decide +kernel
theorem c1712tr_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712tr.values = true := by
  decide +kernel
theorem c1712t_closed : every (GhostNGram.checkLocal c1712M c1712S 1) c1712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1712tl c1712tr (by decide +kernel) c1712tl_closed c1712tr_closed
noncomputable def c1712 : VerifiedNonhalting4 := ⟨c1712M,
  GhostNGram.check_neverHalts c1712M c1712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1712t_closed)⟩
noncomputable def c1713M : Machine 4 := unpackMachine4 12398633217
noncomputable def c1713tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a385e1948b48000382001377be1948b4800381d0012f7be194004c2ef865037201c2f4009cc2ef7c00272385df0009cbdef7c0000000006016938000180027377bdf000000003201
noncomputable def c1713tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20e1492f00010bc28dc0003df0a2700010a49a4c0458070a27000177c289c04580004830000f85120c004ddf0cd2001a3853328004bdf0cd200130bc33480005e14483
noncomputable def c1713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872334) c1713tl c1713tr
noncomputable def c1713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x385c70a42f0bbe0f7c003842efbbdef7bc0018000), (unpackWindows 6 3 5 0x6808b22d200240020000), c1713t⟩
theorem c1713tl_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tl.values = true := by
  decide +kernel
theorem c1713tr_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713tr.values = true := by
  decide +kernel
theorem c1713t_closed : every (GhostNGram.checkLocal c1713M c1713S 2) c1713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872334) c1713tl c1713tr (by decide +kernel) c1713tl_closed c1713tr_closed
noncomputable def c1713 : VerifiedNonhalting4 := ⟨c1713M,
  GhostNGram.check_neverHalts c1713M c1713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1713t_closed)⟩
noncomputable def c1714M : Machine 4 := unpackMachine4 16238633217
noncomputable def c1714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cfcc3300fb03e0cffccdf304ccdc304030f0c00c13307c32
noncomputable def c1714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1714t⟩
theorem c1714t_closed : every (GhostNGram.checkLocal c1714M c1714S 1) c1714t.values = true := by
  decide +kernel
noncomputable def c1714 : VerifiedNonhalting4 := ⟨c1714M,
  GhostNGram.check_neverHalts c1714M c1714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1714t_closed)⟩
noncomputable def c1715M : Machine 4 := unpackMachine4 18798633217
noncomputable def c1715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f33ccc33f0cfcf300fbccdf0c80c100c3c303337c3e
noncomputable def c1715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1715t⟩
theorem c1715t_closed : every (GhostNGram.checkLocal c1715M c1715S 1) c1715t.values = true := by
  decide +kernel
noncomputable def c1715 : VerifiedNonhalting4 := ⟨c1715M,
  GhostNGram.check_neverHalts c1715M c1715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1715t_closed)⟩
noncomputable def c1716M : Machine 4 := unpackMachine4 23918633217
noncomputable def c1716t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f000f80cfe0c0ccf0cd000c3f03000304f032
noncomputable def c1716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1716t⟩
theorem c1716t_closed : every (GhostNGram.checkLocal c1716M c1716S 2) c1716t.values = true := by
  decide +kernel
noncomputable def c1716 : VerifiedNonhalting4 := ⟨c1716M,
  GhostNGram.check_neverHalts c1716M c1716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1716t_closed)⟩
noncomputable def c1717M : Machine 4 := unpackMachine4 25198633217
noncomputable def c1717tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc3ffe0f3f833fe0c0ccf032000f800c1000c3f0303c33430fe
noncomputable def c1717tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fff3fffcf3ff00ffc33ff03ffc0cff0f3fc30ff0ccfcf33f3c3fcfcff
noncomputable def c1717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c1717tl c1717tr
noncomputable def c1717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c1717t⟩
theorem c1717tl_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tl.values = true := by
  decide +kernel
theorem c1717tr_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717tr.values = true := by
  decide +kernel
theorem c1717t_closed : every (GhostNGram.checkLocal c1717M c1717S 2) c1717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c1717tl c1717tr (by decide +kernel) c1717tl_closed c1717tr_closed
noncomputable def c1717 : VerifiedNonhalting4 := ⟨c1717M,
  GhostNGram.check_neverHalts c1717M c1717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1717t_closed)⟩
noncomputable def c1718M : Machine 4 := unpackMachine4 25198673217
noncomputable def c1718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbc3200f8cfd00c3c300307cfd
noncomputable def c1718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30cc3f3f0ffcff
noncomputable def c1718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1718tl c1718tr
noncomputable def c1718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1718t⟩
theorem c1718tl_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tl.values = true := by
  decide +kernel
theorem c1718tr_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718tr.values = true := by
  decide +kernel
theorem c1718t_closed : every (GhostNGram.checkLocal c1718M c1718S 1) c1718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1718tl c1718tr (by decide +kernel) c1718tl_closed c1718tr_closed
noncomputable def c1718 : VerifiedNonhalting4 := ⟨c1718M,
  GhostNGram.check_neverHalts c1718M c1718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1718t_closed)⟩
noncomputable def c1719M : Machine 4 := unpackMachine4 878689237
noncomputable def c1719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cfc3200f8cfd03070c1f3f4fcc0f333cc0330030f0c000cc333fcc
noncomputable def c1719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1719t⟩
theorem c1719t_closed : every (GhostNGram.checkLocal c1719M c1719S 1) c1719t.values = true := by
  decide +kernel
noncomputable def c1719 : VerifiedNonhalting4 := ⟨c1719M,
  GhostNGram.check_neverHalts c1719M c1719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1719t_closed)⟩
noncomputable def c1720M : Machine 4 := unpackMachine4 878689337
noncomputable def c1720tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff000033f0f0ff3c3f3f0ff0c3f330000c3f030030c3ff30
noncomputable def c1720tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff0cfc333f30c03c30ff0c3f033fc0c3c033f00c0f030f30c
noncomputable def c1720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c1720tll c1720tlr
noncomputable def c1720trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0323f0c8fcfd3cff4fffdfff3000c10cf33f3cc0ff30f0fd
noncomputable def c1720trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33330fccc0c3e0c0cc3c333cfc8fff23fcc8f0f23f3c8003e
noncomputable def c1720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1720trl c1720trr
noncomputable def c1720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261324) c1720tl c1720tr
noncomputable def c1720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1720t⟩
theorem c1720tll_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tll.values = true := by
  decide +kernel
theorem c1720tlr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tlr.values = true := by
  decide +kernel
theorem c1720tl_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c1720tll c1720tlr (by decide +kernel) c1720tll_closed c1720tlr_closed
theorem c1720trl_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720trl.values = true := by
  decide +kernel
theorem c1720trr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720trr.values = true := by
  decide +kernel
theorem c1720tr_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1720trl c1720trr (by decide +kernel) c1720trl_closed c1720trr_closed
theorem c1720t_closed : every (GhostNGram.checkLocal c1720M c1720S 2) c1720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261324) c1720tl c1720tr (by decide +kernel) c1720tl_closed c1720tr_closed
noncomputable def c1720 : VerifiedNonhalting4 := ⟨c1720M,
  GhostNGram.check_neverHalts c1720M c1720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1720t_closed)⟩
noncomputable def c1721M : Machine 4 := unpackMachine4 878689437
noncomputable def c1721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c33f3f40c133f7c323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1721t⟩
theorem c1721t_closed : every (GhostNGram.checkLocal c1721M c1721S 1) c1721t.values = true := by
  decide +kernel
noncomputable def c1721 : VerifiedNonhalting4 := ⟨c1721M,
  GhostNGram.check_neverHalts c1721M c1721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1721t_closed)⟩
noncomputable def c1722M : Machine 4 := unpackMachine4 878689457
noncomputable def c1722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30cccfdf3f7c323ff3ffc00c3c300ff00c1
noncomputable def c1722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1722t⟩
theorem c1722t_closed : every (GhostNGram.checkLocal c1722M c1722S 1) c1722t.values = true := by
  decide +kernel
noncomputable def c1722 : VerifiedNonhalting4 := ⟨c1722M,
  GhostNGram.check_neverHalts c1722M c1722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1722t_closed)⟩
noncomputable def c1723M : Machine 4 := unpackMachine4 3438697217
noncomputable def c1723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33f40fdc3f7fc1cf04fc1c0f7cc1c304cc1c00403030c3c3003043c1
noncomputable def c1723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cc0f333f3fec3f83fe30cf03ef0c803efff43fdcff4ffd00c80fe
noncomputable def c1723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1723tl c1723tr
noncomputable def c1723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1723t⟩
theorem c1723tl_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tl.values = true := by
  decide +kernel
theorem c1723tr_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723tr.values = true := by
  decide +kernel
theorem c1723t_closed : every (GhostNGram.checkLocal c1723M c1723S 1) c1723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1723tl c1723tr (by decide +kernel) c1723tl_closed c1723tr_closed
noncomputable def c1723 : VerifiedNonhalting4 := ⟨c1723M,
  GhostNGram.check_neverHalts c1723M c1723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1723t_closed)⟩
noncomputable def c1724M : Machine 4 := unpackMachine4 4718697217
noncomputable def c1724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdc3f7fc103f4cfdcf070c10f07c3000c0c300304fc1
noncomputable def c1724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf30cc3fecff8c0f03f803ec0fb0323ff7ffdf0cb0fe
noncomputable def c1724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1724tl c1724tr
noncomputable def c1724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1724t⟩
theorem c1724tl_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tl.values = true := by
  decide +kernel
theorem c1724tr_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724tr.values = true := by
  decide +kernel
theorem c1724t_closed : every (GhostNGram.checkLocal c1724M c1724S 1) c1724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1724tl c1724tr (by decide +kernel) c1724tl_closed c1724tr_closed
noncomputable def c1724 : VerifiedNonhalting4 := ⟨c1724M,
  GhostNGram.check_neverHalts c1724M c1724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1724t_closed)⟩
noncomputable def c1725M : Machine 4 := unpackMachine4 5998697217
noncomputable def c1725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cbffd30cb3fdf3f43fd3ff7fc1cf04fc1c304030f0c00c10f04cfd
noncomputable def c1725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c3cfcf3f0cf303c0cf333c00fc0ccc33cff80fec3f83fe00cf00f
noncomputable def c1725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1725tl c1725tr
noncomputable def c1725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1725t⟩
theorem c1725tl_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tl.values = true := by
  decide +kernel
theorem c1725tr_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725tr.values = true := by
  decide +kernel
theorem c1725t_closed : every (GhostNGram.checkLocal c1725M c1725S 1) c1725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1725tl c1725tr (by decide +kernel) c1725tl_closed c1725tr_closed
noncomputable def c1725 : VerifiedNonhalting4 := ⟨c1725M,
  GhostNGram.check_neverHalts c1725M c1725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1725t_closed)⟩
noncomputable def c1726M : Machine 4 := unpackMachine4 9838697217
noncomputable def c1726tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5e5773900015cddce40020eb9baddc76000ea740458075ca50001595dce4000573771122d2000ea763b380001800000000060169380001800000000c805d1d8003a9d
noncomputable def c1726tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x766f2bc574779bcaf15d1dcaf2bc5dc76cbcaf140074af2bc5dc772bcaf1771d8eb2bc5001ccbcaf140070eb2bc574760032f1771d800cbc574763acaf15d1db2f2bc5
noncomputable def c1726tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 99841849) c1726tlll c1726tllr
noncomputable def c1726tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x371de6f9bc503a201d73b400766f9bc574772be6f1771dcaf9bc574779be6f15d1db2f9bc5dc76cbe6f1771d8eb9bc5001c3ae6f15d1d8eb9bc5001ccbe6f140074af9bc5
noncomputable def c1726tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x371d80003820008000163a3b8df37ced8ee35cdf3b40e8df37ced22d20000e080e8de57ced8ee3795f3b40e8d657ced03a2065f3b63b88197ced8ee3595f3b40e8d737ced
noncomputable def c1726tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2454708509933) c1726tlrl c1726tlrr
noncomputable def c1726tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3787598015429) c1726tll c1726tlr
noncomputable def c1726trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x371dcaf28de001d9bca3780074af28de7476cbca37b71db2f28de74772bca379d1d8eb28dedc763aca37b71d800c8dedc76000e359d1d800c8de001c3aca37800732f28de
noncomputable def c1726trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1d1de6f98dedc779be637b71dcaf98de001d2be6379d1dcaf98de001d9be637800732f98de7476cbe6379d1d8eb98dedc779bca3780070eb98dedc763ae637b71db2f98de
noncomputable def c1726trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2000891619550) c1726trll c1726trlr
noncomputable def c1726trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x23b8d737dcb03a37cdf72e3b8de57dcb8ee3595f72c0e8de57dcb03a35cdf72c0e88197dcb8ee2065f72c0e88075dcb8ee2000183e3b88000db38ee201d772c0e8d657dcb
noncomputable def c1726trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3a37cde59e3b8df379678ee3795e59c0e8d7379678ee35cde59c0e8d6579678ee3595e59c0e8819796703a201d659e3b880759678ee2065e59c0e8de57967
noncomputable def c1726trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2454807870923) c1726trrl c1726trrr
noncomputable def c1726tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18656265347) c1726trl c1726trr
noncomputable def c1726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2000783685846) c1726tl c1726tr
noncomputable def c1726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x66f995f2cbe475cdf37ae6f795eb2b819700eb9bca57932f21d6400300018000), (unpackWindows 9 3 5 0x6e3b74771dc40e8800e011645a40020000), c1726t⟩
theorem c1726tlll_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tlll.values = true := by
  decide +kernel
theorem c1726tllr_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tllr.values = true := by
  decide +kernel
theorem c1726tll_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 99841849) c1726tlll c1726tllr (by decide +kernel) c1726tlll_closed c1726tllr_closed
theorem c1726tlrl_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tlrl.values = true := by
  decide +kernel
theorem c1726tlrr_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tlrr.values = true := by
  decide +kernel
theorem c1726tlr_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2454708509933) c1726tlrl c1726tlrr (by decide +kernel) c1726tlrl_closed c1726tlrr_closed
theorem c1726tl_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3787598015429) c1726tll c1726tlr (by decide +kernel) c1726tll_closed c1726tlr_closed
theorem c1726trll_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726trll.values = true := by
  decide +kernel
theorem c1726trlr_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726trlr.values = true := by
  decide +kernel
theorem c1726trl_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2000891619550) c1726trll c1726trlr (by decide +kernel) c1726trll_closed c1726trlr_closed
theorem c1726trrl_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726trrl.values = true := by
  decide +kernel
theorem c1726trrr_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726trrr.values = true := by
  decide +kernel
theorem c1726trr_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2454807870923) c1726trrl c1726trrr (by decide +kernel) c1726trrl_closed c1726trrr_closed
theorem c1726tr_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18656265347) c1726trl c1726trr (by decide +kernel) c1726trl_closed c1726trr_closed
theorem c1726t_closed : every (GhostNGram.checkLocal c1726M c1726S 2) c1726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2000783685846) c1726tl c1726tr (by decide +kernel) c1726tl_closed c1726tr_closed
noncomputable def c1726 : VerifiedNonhalting4 := ⟨c1726M,
  GhostNGram.check_neverHalts c1726M c1726S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1726t_closed)⟩
noncomputable def c1727M : Machine 4 := unpackMachine4 11118697217
noncomputable def c1727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf833e3cf8c3ef0c803ef0f8ffdf3f43fd0f04030f0c00c133f7ffd
noncomputable def c1727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fff3303cccff3cfc3333cfffef3f83fe30ccff3
noncomputable def c1727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1727tl c1727tr
noncomputable def c1727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1727t⟩
theorem c1727tl_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tl.values = true := by
  decide +kernel
theorem c1727tr_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727tr.values = true := by
  decide +kernel
theorem c1727t_closed : every (GhostNGram.checkLocal c1727M c1727S 1) c1727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1727tl c1727tr (by decide +kernel) c1727tl_closed c1727tr_closed
noncomputable def c1727 : VerifiedNonhalting4 := ⟨c1727M,
  GhostNGram.check_neverHalts c1727M c1727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1727t_closed)⟩
noncomputable def c1728M : Machine 4 := unpackMachine4 12398697217
noncomputable def c1728tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfff4f0323c3f433fd03ff4fff000304f0f0000c3f0303cfc00fc1
noncomputable def c1728tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cf0ff3c030f03c3c30cf03ff830330fcc8003e00ff80c33
noncomputable def c1728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c1728tl c1728tr
noncomputable def c1728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1728t⟩
theorem c1728tl_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tl.values = true := by
  decide +kernel
theorem c1728tr_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728tr.values = true := by
  decide +kernel
theorem c1728t_closed : every (GhostNGram.checkLocal c1728M c1728S 2) c1728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c1728tl c1728tr (by decide +kernel) c1728tl_closed c1728tr_closed
noncomputable def c1728 : VerifiedNonhalting4 := ⟨c1728M,
  GhostNGram.check_neverHalts c1728M c1728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1728t_closed)⟩
noncomputable def c1729M : Machine 4 := unpackMachine4 16238697217
noncomputable def c1729tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfdc3f4cfdf0f4fc1ff040fd0f040c1c307c3000c0c30f0073c1
noncomputable def c1729tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33fcfff30cc3fecff8c3f03fbc3200fbffdcff4ffdc0cb0fe
noncomputable def c1729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1729tl c1729tr
noncomputable def c1729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1729t⟩
theorem c1729tl_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tl.values = true := by
  decide +kernel
theorem c1729tr_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729tr.values = true := by
  decide +kernel
theorem c1729t_closed : every (GhostNGram.checkLocal c1729M c1729S 1) c1729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1729tl c1729tr (by decide +kernel) c1729tl_closed c1729tr_closed
noncomputable def c1729 : VerifiedNonhalting4 := ⟨c1729M,
  GhostNGram.check_neverHalts c1729M c1729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1729t_closed)⟩
noncomputable def c1730M : Machine 4 := unpackMachine4 17518697217
noncomputable def c1730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfbc3e3ff7ffdf0c8cfdf3f40c100c3c300f043fd
noncomputable def c1730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff30cfc33f3f83fefff8c3f
noncomputable def c1730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1730tl c1730tr
noncomputable def c1730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1730t⟩
theorem c1730tl_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tl.values = true := by
  decide +kernel
theorem c1730tr_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730tr.values = true := by
  decide +kernel
theorem c1730t_closed : every (GhostNGram.checkLocal c1730M c1730S 1) c1730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1730tl c1730tr (by decide +kernel) c1730tl_closed c1730tr_closed
noncomputable def c1730 : VerifiedNonhalting4 := ⟨c1730M,
  GhostNGram.check_neverHalts c1730M c1730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1730t_closed)⟩
noncomputable def c1731M : Machine 4 := unpackMachine4 18798697217
noncomputable def c1731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c83fd3ff7ffd0f04cfd00c3c300307cfd
noncomputable def c1731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f03f83fe30cfc3f
noncomputable def c1731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1731tl c1731tr
noncomputable def c1731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1731t⟩
theorem c1731tl_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tl.values = true := by
  decide +kernel
theorem c1731tr_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731tr.values = true := by
  decide +kernel
theorem c1731t_closed : every (GhostNGram.checkLocal c1731M c1731S 1) c1731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1731tl c1731tr (by decide +kernel) c1731tl_closed c1731tr_closed
noncomputable def c1731 : VerifiedNonhalting4 := ⟨c1731M,
  GhostNGram.check_neverHalts c1731M c1731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1731t_closed)⟩
noncomputable def c1732M : Machine 4 := unpackMachine4 22638697217
noncomputable def c1732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd33f7cfd0ff43c100c3c3003040fd
noncomputable def c1732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3fef0c803e03f8c33
noncomputable def c1732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1732tl c1732tr
noncomputable def c1732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1732t⟩
theorem c1732tl_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tl.values = true := by
  decide +kernel
theorem c1732tr_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732tr.values = true := by
  decide +kernel
theorem c1732t_closed : every (GhostNGram.checkLocal c1732M c1732S 1) c1732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1732tl c1732tr (by decide +kernel) c1732tl_closed c1732tr_closed
noncomputable def c1732 : VerifiedNonhalting4 := ⟨c1732M,
  GhostNGram.check_neverHalts c1732M c1732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1732t_closed)⟩
noncomputable def c1733M : Machine 4 := unpackMachine4 23918697217
noncomputable def c1733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff43c100c3c300304cfd
noncomputable def c1733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffcc3f33fc3fef0c803e03f8c33
noncomputable def c1733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1733tl c1733tr
noncomputable def c1733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1733t⟩
theorem c1733tl_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tl.values = true := by
  decide +kernel
theorem c1733tr_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733tr.values = true := by
  decide +kernel
theorem c1733t_closed : every (GhostNGram.checkLocal c1733M c1733S 1) c1733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1733tl c1733tr (by decide +kernel) c1733tl_closed c1733tr_closed
noncomputable def c1733 : VerifiedNonhalting4 := ⟨c1733M,
  GhostNGram.check_neverHalts c1733M c1733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1733t_closed)⟩
noncomputable def c1734M : Machine 4 := unpackMachine4 25198697217
noncomputable def c1734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf80fe3ff7ffdf0c8cfdf3f40c100c3c300f043fd
noncomputable def c1734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fcc330ff8ffe0fcc0ff
noncomputable def c1734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1734tl c1734tr
noncomputable def c1734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1734t⟩
theorem c1734tl_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tl.values = true := by
  decide +kernel
theorem c1734tr_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734tr.values = true := by
  decide +kernel
theorem c1734t_closed : every (GhostNGram.checkLocal c1734M c1734S 1) c1734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1734tl c1734tr (by decide +kernel) c1734tl_closed c1734tr_closed
noncomputable def c1734 : VerifiedNonhalting4 := ⟨c1734M,
  GhostNGram.check_neverHalts c1734M c1734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1734t_closed)⟩
noncomputable def c1735M : Machine 4 := unpackMachine4 4718705217
noncomputable def c1735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333cffe0ffb3fefff803ef3f7c32c304030f0c00c133f703e
noncomputable def c1735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1735t⟩
theorem c1735t_closed : every (GhostNGram.checkLocal c1735M c1735S 1) c1735t.values = true := by
  decide +kernel
noncomputable def c1735 : VerifiedNonhalting4 := ⟨c1735M,
  GhostNGram.check_neverHalts c1735M c1735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1735t_closed)⟩
noncomputable def c1736M : Machine 4 := unpackMachine4 5998705217
noncomputable def c1736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef3f4c32f0cb0c100c3c300304cfd
noncomputable def c1736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c033cff8ffefff8c33
noncomputable def c1736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1736tl c1736tr
noncomputable def c1736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1736t⟩
theorem c1736tl_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tl.values = true := by
  decide +kernel
theorem c1736tr_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736tr.values = true := by
  decide +kernel
theorem c1736t_closed : every (GhostNGram.checkLocal c1736M c1736S 1) c1736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1736tl c1736tr (by decide +kernel) c1736tl_closed c1736tr_closed
noncomputable def c1736 : VerifiedNonhalting4 := ⟨c1736M,
  GhostNGram.check_neverHalts c1736M c1736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1736t_closed)⟩
noncomputable def c1737M : Machine 4 := unpackMachine4 11118705217
noncomputable def c1737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf803ef0f833e33f7cfd00c3c300307c32
noncomputable def c1737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33cfcf3333cc330ff8ffefffbc33
noncomputable def c1737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c1737tl c1737tr
noncomputable def c1737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1737t⟩
theorem c1737tl_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tl.values = true := by
  decide +kernel
theorem c1737tr_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737tr.values = true := by
  decide +kernel
theorem c1737t_closed : every (GhostNGram.checkLocal c1737M c1737S 1) c1737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c1737tl c1737tr (by decide +kernel) c1737tl_closed c1737tr_closed
noncomputable def c1737 : VerifiedNonhalting4 := ⟨c1737M,
  GhostNGram.check_neverHalts c1737M c1737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1737t_closed)⟩
noncomputable def c1738M : Machine 4 := unpackMachine4 12398705217
noncomputable def c1738tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x5ef1aa6000800016380458071aa600137bde3940068dd78e50012ebde3948b480003820000000c80409cdef7bb8037201baf2009c8dd7bb80000000060169380001800272ebdeee08b4800389d
noncomputable def c1738tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xebba55c0005eee957002b7bddd1c00a8dd7747002aebddd1c045806e9570008374a4bc0005dd24830000e949a4c0068dd2cca0012ebbb328004deeecca0116000120c8ba8003747
noncomputable def c1738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61807286) c1738tl c1738tr
noncomputable def c1738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5ef775ee375c6e95eee75dc01b80018000), (unpackWindows 6 3 5 0x6808b22d200240020000), c1738t⟩
theorem c1738tl_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tl.values = true := by
  decide +kernel
theorem c1738tr_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738tr.values = true := by
  decide +kernel
theorem c1738t_closed : every (GhostNGram.checkLocal c1738M c1738S 2) c1738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61807286) c1738tl c1738tr (by decide +kernel) c1738tl_closed c1738tr_closed
noncomputable def c1738 : VerifiedNonhalting4 := ⟨c1738M,
  GhostNGram.check_neverHalts c1738M c1738S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1738t_closed)⟩
noncomputable def c1739M : Machine 4 := unpackMachine4 17518705217
noncomputable def c1739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccfffff83fe3ff8c3300fbcfdf0c80c100c3c3033f7c3e
noncomputable def c1739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1739t⟩
theorem c1739t_closed : every (GhostNGram.checkLocal c1739M c1739S 1) c1739t.values = true := by
  decide +kernel
noncomputable def c1739 : VerifiedNonhalting4 := ⟨c1739M,
  GhostNGram.check_neverHalts c1739M c1739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1739t_closed)⟩
noncomputable def c1740M : Machine 4 := unpackMachine4 18798705217
noncomputable def c1740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccff30ccffefffbc3300fbcfdf0c80c100c3c3033f43fe
noncomputable def c1740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1740t⟩
theorem c1740t_closed : every (GhostNGram.checkLocal c1740M c1740S 1) c1740t.values = true := by
  decide +kernel
noncomputable def c1740 : VerifiedNonhalting4 := ⟨c1740M,
  GhostNGram.check_neverHalts c1740M c1740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1740t_closed)⟩
noncomputable def c1741M : Machine 4 := unpackMachine4 23918705217
noncomputable def c1741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffe30cfcfdf0c80c100c3c3033f403e
noncomputable def c1741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1741t⟩
theorem c1741t_closed : every (GhostNGram.checkLocal c1741M c1741S 1) c1741t.values = true := by
  decide +kernel
noncomputable def c1741 : VerifiedNonhalting4 := ⟨c1741M,
  GhostNGram.check_neverHalts c1741M c1741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1741t_closed)⟩
noncomputable def c1742M : Machine 4 := unpackMachine4 25198705217
noncomputable def c1742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fef0c803e33f8cfd00c3c300307cfd
noncomputable def c1742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ffff8c330fcccff
noncomputable def c1742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1742tl c1742tr
noncomputable def c1742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1742t⟩
theorem c1742tl_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tl.values = true := by
  decide +kernel
theorem c1742tr_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742tr.values = true := by
  decide +kernel
theorem c1742t_closed : every (GhostNGram.checkLocal c1742M c1742S 1) c1742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1742tl c1742tr (by decide +kernel) c1742tl_closed c1742tr_closed
noncomputable def c1742 : VerifiedNonhalting4 := ⟨c1742M,
  GhostNGram.check_neverHalts c1742M c1742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1742t_closed)⟩
noncomputable def c1743M : Machine 4 := unpackMachine4 3438713217
noncomputable def c1743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcbc32c3f4cfdf3f40c1c307c3000c0c30c0040fd
noncomputable def c1743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03c3cfcf3f3f33fccc3333fbcfe0fcfff3
noncomputable def c1743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1743tl c1743tr
noncomputable def c1743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1743t⟩
theorem c1743tl_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tl.values = true := by
  decide +kernel
theorem c1743tr_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743tr.values = true := by
  decide +kernel
theorem c1743t_closed : every (GhostNGram.checkLocal c1743M c1743S 1) c1743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1743tl c1743tr (by decide +kernel) c1743tl_closed c1743tr_closed
noncomputable def c1743 : VerifiedNonhalting4 := ⟨c1743M,
  GhostNGram.check_neverHalts c1743M c1743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1743t_closed)⟩
noncomputable def c1744M : Machine 4 := unpackMachine4 4718713217
noncomputable def c1744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3e03fb03233f7cfdf0cb0c103f7c3000c0c3003070fd
noncomputable def c1744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf303fc0fcf3f3f33fccc3333fbcfe0fcfff3
noncomputable def c1744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1744tl c1744tr
noncomputable def c1744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1744t⟩
theorem c1744tl_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tl.values = true := by
  decide +kernel
theorem c1744tr_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744tr.values = true := by
  decide +kernel
theorem c1744t_closed : every (GhostNGram.checkLocal c1744M c1744S 1) c1744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1744tl c1744tr (by decide +kernel) c1744tl_closed c1744tr_closed
noncomputable def c1744 : VerifiedNonhalting4 := ⟨c1744M,
  GhostNGram.check_neverHalts c1744M c1744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1744t_closed)⟩
noncomputable def c1745M : Machine 4 := unpackMachine4 5998713217
noncomputable def c1745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ef3f4c32f0cb0c100c3c300304cfd
noncomputable def c1745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf30cc00f033c3cf
noncomputable def c1745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1745tl c1745tr
noncomputable def c1745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1745t⟩
theorem c1745tl_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tl.values = true := by
  decide +kernel
theorem c1745tr_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745tr.values = true := by
  decide +kernel
theorem c1745t_closed : every (GhostNGram.checkLocal c1745M c1745S 1) c1745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1745tl c1745tr (by decide +kernel) c1745tl_closed c1745tr_closed
noncomputable def c1745 : VerifiedNonhalting4 := ⟨c1745M,
  GhostNGram.check_neverHalts c1745M c1745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1745t_closed)⟩
noncomputable def c1746M : Machine 4 := unpackMachine4 11118713217
noncomputable def c1746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf833e3cf8c3e0cc803ef0f83fd33f7cfd3fc0030f0c0cf00307c32
noncomputable def c1746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcff03cff3ffcfccff3cfc3333cfffef3f8ffe30cc3f3
noncomputable def c1746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1746tl c1746tr
noncomputable def c1746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1746t⟩
theorem c1746tl_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tl.values = true := by
  decide +kernel
theorem c1746tr_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746tr.values = true := by
  decide +kernel
theorem c1746t_closed : every (GhostNGram.checkLocal c1746M c1746S 1) c1746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1746tl c1746tr (by decide +kernel) c1746tl_closed c1746tr_closed
noncomputable def c1746 : VerifiedNonhalting4 := ⟨c1746M,
  GhostNGram.check_neverHalts c1746M c1746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1746t_closed)⟩
noncomputable def c1747M : Machine 4 := unpackMachine4 16238713217
noncomputable def c1747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffc03e30cc3ff33f7cfd00c3c300307c32
noncomputable def c1747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1747t⟩
theorem c1747t_closed : every (GhostNGram.checkLocal c1747M c1747S 1) c1747t.values = true := by
  decide +kernel
noncomputable def c1747 : VerifiedNonhalting4 := ⟨c1747M,
  GhostNGram.check_neverHalts c1747M c1747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1747t_closed)⟩
noncomputable def c1748M : Machine 4 := unpackMachine4 17518713217
noncomputable def c1748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffcfe30cc3ff00fbcfdf0c80c100c3c3033f4cfe
noncomputable def c1748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1748t⟩
theorem c1748t_closed : every (GhostNGram.checkLocal c1748M c1748S 1) c1748t.values = true := by
  decide +kernel
noncomputable def c1748 : VerifiedNonhalting4 := ⟨c1748M,
  GhostNGram.check_neverHalts c1748M c1748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1748t_closed)⟩
noncomputable def c1749M : Machine 4 := unpackMachine4 18798713217
noncomputable def c1749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc33f0ffcff00fbcfdf0c80c100c3c3033f4c33
noncomputable def c1749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1749t⟩
theorem c1749t_closed : every (GhostNGram.checkLocal c1749M c1749S 1) c1749t.values = true := by
  decide +kernel
noncomputable def c1749 : VerifiedNonhalting4 := ⟨c1749M,
  GhostNGram.check_neverHalts c1749M c1749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1749t_closed)⟩
noncomputable def c1750M : Machine 4 := unpackMachine4 22638713217
noncomputable def c1750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c803e0ff4ffdfff40fd33f40c100c3c300f07cfd
noncomputable def c1750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fcffe33f83fe30cfc3f
noncomputable def c1750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1750tl c1750tr
noncomputable def c1750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1750t⟩
theorem c1750tl_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tl.values = true := by
  decide +kernel
theorem c1750tr_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750tr.values = true := by
  decide +kernel
theorem c1750t_closed : every (GhostNGram.checkLocal c1750M c1750S 1) c1750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1750tl c1750tr (by decide +kernel) c1750tl_closed c1750tr_closed
noncomputable def c1750 : VerifiedNonhalting4 := ⟨c1750M,
  GhostNGram.check_neverHalts c1750M c1750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1750t_closed)⟩
noncomputable def c1751M : Machine 4 := unpackMachine4 23918713217
noncomputable def c1751t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff000f80ffe0c0ccf0fd000c3f03000304f032
noncomputable def c1751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c1751t⟩
theorem c1751t_closed : every (GhostNGram.checkLocal c1751M c1751S 2) c1751t.values = true := by
  decide +kernel
noncomputable def c1751 : VerifiedNonhalting4 := ⟨c1751M,
  GhostNGram.check_neverHalts c1751M c1751S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1751t_closed)⟩
noncomputable def c1752M : Machine 4 := unpackMachine4 25198713217
noncomputable def c1752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbc3200f8cfd00c3c300307cfd
noncomputable def c1752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff30cc3f3f0ffcff
noncomputable def c1752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c1752tl c1752tr
noncomputable def c1752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1752t⟩
theorem c1752tl_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tl.values = true := by
  decide +kernel
theorem c1752tr_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752tr.values = true := by
  decide +kernel
theorem c1752t_closed : every (GhostNGram.checkLocal c1752M c1752S 1) c1752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c1752tl c1752tr (by decide +kernel) c1752tl_closed c1752tr_closed
noncomputable def c1752 : VerifiedNonhalting4 := ⟨c1752M,
  GhostNGram.check_neverHalts c1752M c1752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1752t_closed)⟩
noncomputable def c1753M : Machine 4 := unpackMachine4 879409257
noncomputable def c1753tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c33f300c3330c0cc333000c0c30f0c0f30
noncomputable def c1753tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300dc304cc1f307fcc3333ccc3f300c1
noncomputable def c1753tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16140) c1753tll c1753tlr
noncomputable def c1753trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303efccbcf200fbccd03370cd3337c32
noncomputable def c1753trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ccff3333ccc330cfb33efcfbc33
noncomputable def c1753tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1753trl c1753trr
noncomputable def c1753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c1753tl c1753tr
noncomputable def c1753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1753t⟩
theorem c1753tll_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tll.values = true := by
  decide +kernel
theorem c1753tlr_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tlr.values = true := by
  decide +kernel
theorem c1753tl_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16140) c1753tll c1753tlr (by decide +kernel) c1753tll_closed c1753tlr_closed
theorem c1753trl_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753trl.values = true := by
  decide +kernel
theorem c1753trr_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753trr.values = true := by
  decide +kernel
theorem c1753tr_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1753trl c1753trr (by decide +kernel) c1753trl_closed c1753trr_closed
theorem c1753t_closed : every (GhostNGram.checkLocal c1753M c1753S 1) c1753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c1753tl c1753tr (by decide +kernel) c1753tl_closed c1753tr_closed
noncomputable def c1753 : VerifiedNonhalting4 := ⟨c1753M,
  GhostNGram.check_neverHalts c1753M c1753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1753t_closed)⟩
noncomputable def c1754M : Machine 4 := unpackMachine4 879457257
noncomputable def c1754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f7c0103070c13333ccc00c0cf0f3c0c01
noncomputable def c1754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf032f0c803ecff4ffd33f7cfd0ff7ffd
noncomputable def c1754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1754tl c1754tr
noncomputable def c1754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1754t⟩
theorem c1754tl_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tl.values = true := by
  decide +kernel
theorem c1754tr_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754tr.values = true := by
  decide +kernel
theorem c1754t_closed : every (GhostNGram.checkLocal c1754M c1754S 1) c1754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1754tl c1754tr (by decide +kernel) c1754tl_closed c1754tr_closed
noncomputable def c1754 : VerifiedNonhalting4 := ⟨c1754M,
  GhostNGram.check_neverHalts c1754M c1754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1754t_closed)⟩
noncomputable def c1755M : Machine 4 := unpackMachine4 3439361297
noncomputable def c1755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c304ccc00c00f0c3c0001
noncomputable def c1755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc3f8c33c03c03e3f04032f0c80fe
noncomputable def c1755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1755tl c1755tr
noncomputable def c1755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1755t⟩
theorem c1755tl_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tl.values = true := by
  decide +kernel
theorem c1755tr_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755tr.values = true := by
  decide +kernel
theorem c1755t_closed : every (GhostNGram.checkLocal c1755M c1755S 1) c1755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1755tl c1755tr (by decide +kernel) c1755tl_closed c1755tr_closed
noncomputable def c1755 : VerifiedNonhalting4 := ⟨c1755M,
  GhostNGram.check_neverHalts c1755M c1755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1755t_closed)⟩
noncomputable def c1756M : Machine 4 := unpackMachine4 11119361297
noncomputable def c1756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f003f00f03fbc3200f8c3300c80c10f040cc00c00f03330c32
noncomputable def c1756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1756t⟩
theorem c1756t_closed : every (GhostNGram.checkLocal c1756M c1756S 1) c1756t.values = true := by
  decide +kernel
noncomputable def c1756 : VerifiedNonhalting4 := ⟨c1756M,
  GhostNGram.check_neverHalts c1756M c1756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1756t_closed)⟩
noncomputable def c1757M : Machine 4 := unpackMachine4 23919361297
noncomputable def c1757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f20f07c3233c83cc00c03f033300c1
noncomputable def c1757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0fff03f03f83fe30ccc3f
noncomputable def c1757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1757tl c1757tr
noncomputable def c1757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1757t⟩
theorem c1757tl_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tl.values = true := by
  decide +kernel
theorem c1757tr_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757tr.values = true := by
  decide +kernel
theorem c1757t_closed : every (GhostNGram.checkLocal c1757M c1757S 1) c1757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1757tl c1757tr (by decide +kernel) c1757tl_closed c1757tr_closed
noncomputable def c1757 : VerifiedNonhalting4 := ⟨c1757M,
  GhostNGram.check_neverHalts c1757M c1757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1757t_closed)⟩
noncomputable def c1758M : Machine 4 := unpackMachine4 879361337
noncomputable def c1758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0323f0c833cc0ff3000c103c3030cc000c00c3000c303ccc
noncomputable def c1758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33330fccc0c3e0c0cc3c333cfc8fff23fcc8f0f23f3c8003e
noncomputable def c1758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1758tl c1758tr
noncomputable def c1758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1758t⟩
theorem c1758tl_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tl.values = true := by
  decide +kernel
theorem c1758tr_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758tr.values = true := by
  decide +kernel
theorem c1758t_closed : every (GhostNGram.checkLocal c1758M c1758S 2) c1758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1758tl c1758tr (by decide +kernel) c1758tl_closed c1758tr_closed
noncomputable def c1758 : VerifiedNonhalting4 := ⟨c1758M,
  GhostNGram.check_neverHalts c1758M c1758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1758t_closed)⟩
noncomputable def c1759M : Machine 4 := unpackMachine4 879377357
noncomputable def c1759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33f0c803e0304030333030d
noncomputable def c1759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1759t⟩
theorem c1759t_closed : every (GhostNGram.checkLocal c1759M c1759S 1) c1759t.values = true := by
  decide +kernel
noncomputable def c1759 : VerifiedNonhalting4 := ⟨c1759M,
  GhostNGram.check_neverHalts c1759M c1759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1759t_closed)⟩
noncomputable def c1760M : Machine 4 := unpackMachine4 879393357
noncomputable def c1760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cfc3303ccc3ef0c803e30ccf0d0c3730d03040303333cccc307f0d
noncomputable def c1760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1760t⟩
theorem c1760t_closed : every (GhostNGram.checkLocal c1760M c1760S 1) c1760t.values = true := by
  decide +kernel
noncomputable def c1760 : VerifiedNonhalting4 := ⟨c1760M,
  GhostNGram.check_neverHalts c1760M c1760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1760t_closed)⟩
noncomputable def c1761M : Machine 4 := unpackMachine4 879409357
noncomputable def c1761tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0323f0c800c100c340f0d0f33033cc000c00c300c3303fcc
noncomputable def c1761tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33330fccc0c3e0c0cc3c333cfc8fff23fcc8f0f23f3c8003e
noncomputable def c1761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62258) c1761tl c1761tr
noncomputable def c1761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1761t⟩
theorem c1761tl_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tl.values = true := by
  decide +kernel
theorem c1761tr_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761tr.values = true := by
  decide +kernel
theorem c1761t_closed : every (GhostNGram.checkLocal c1761M c1761S 2) c1761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62258) c1761tl c1761tr (by decide +kernel) c1761tl_closed c1761tr_closed
noncomputable def c1761 : VerifiedNonhalting4 := ⟨c1761M,
  GhostNGram.check_neverHalts c1761M c1761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1761t_closed)⟩
noncomputable def c1762M : Machine 4 := unpackMachine4 879449357
noncomputable def c1762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc330ff7c3200f80c100c0cf0333033d
noncomputable def c1762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1762t⟩
theorem c1762t_closed : every (GhostNGram.checkLocal c1762M c1762S 1) c1762t.values = true := by
  decide +kernel
noncomputable def c1762 : VerifiedNonhalting4 := ⟨c1762M,
  GhostNGram.check_neverHalts c1762M c1762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1762t_closed)⟩
noncomputable def c1763M : Machine 4 := unpackMachine4 879457357
noncomputable def c1763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30cf33df0c803ec304cc100c0ccc030433d
noncomputable def c1763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1763t⟩
theorem c1763t_closed : every (GhostNGram.checkLocal c1763M c1763S 1) c1763t.values = true := by
  decide +kernel
noncomputable def c1763 : VerifiedNonhalting4 := ⟨c1763M,
  GhostNGram.check_neverHalts c1763M c1763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1763t_closed)⟩
noncomputable def c1764M : Machine 4 := unpackMachine4 879473357
noncomputable def c1764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330cc03ef0fbc33fcf433d3cf7ccc00c0ccc0307c32
noncomputable def c1764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1764t⟩
theorem c1764t_closed : every (GhostNGram.checkLocal c1764M c1764S 1) c1764t.values = true := by
  decide +kernel
noncomputable def c1764 : VerifiedNonhalting4 := ⟨c1764M,
  GhostNGram.check_neverHalts c1764M c1764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1764t_closed)⟩
noncomputable def c1765M : Machine 4 := unpackMachine4 879361377
noncomputable def c1765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf330ccf3efcfbc33f0fbc3200fbccc00c0ccc030433e
noncomputable def c1765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1765t⟩
theorem c1765t_closed : every (GhostNGram.checkLocal c1765M c1765S 1) c1765t.values = true := by
  decide +kernel
noncomputable def c1765 : VerifiedNonhalting4 := ⟨c1765M,
  GhostNGram.check_neverHalts c1765M c1765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1765t_closed)⟩
noncomputable def c1766M : Machine 4 := unpackMachine4 3439361397
noncomputable def c1766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f00f8c3303040303333c32
noncomputable def c1766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1766t⟩
theorem c1766t_closed : every (GhostNGram.checkLocal c1766M c1766S 1) c1766t.values = true := by
  decide +kernel
noncomputable def c1766 : VerifiedNonhalting4 := ⟨c1766M,
  GhostNGram.check_neverHalts c1766M c1766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1766t_closed)⟩
noncomputable def c1767M : Machine 4 := unpackMachine4 4719361397
noncomputable def c1767tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf032003c80fc10ff073fc10c33330cc000c003f030fc000c1
noncomputable def c1767tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33c030f30c3c30cf30ff83033000f8c03e00ffb3033
noncomputable def c1767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196850) c1767tl c1767tr
noncomputable def c1767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1767t⟩
theorem c1767tl_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tl.values = true := by
  decide +kernel
theorem c1767tr_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767tr.values = true := by
  decide +kernel
theorem c1767t_closed : every (GhostNGram.checkLocal c1767M c1767S 2) c1767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196850) c1767tl c1767tr (by decide +kernel) c1767tl_closed c1767tr_closed
noncomputable def c1767 : VerifiedNonhalting4 := ⟨c1767M,
  GhostNGram.check_neverHalts c1767M c1767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1767t_closed)⟩
noncomputable def c1768M : Machine 4 := unpackMachine4 8559361397
noncomputable def c1768tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc3f300cc3333cccf030f0c00c000c3033f0c
noncomputable def c1768tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbcf23fcbff23ccbf320304c32f0c8cf2
noncomputable def c1768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c1768tll c1768tlr
noncomputable def c1768trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333cfc330cccf33fff80330cfbf3ef3f8c33
noncomputable def c1768trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cf0ffc3fccf303fc0f3fcfff3003c30f
noncomputable def c1768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1768trl c1768trr
noncomputable def c1768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1768tl c1768tr
noncomputable def c1768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1768t⟩
theorem c1768tll_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tll.values = true := by
  decide +kernel
theorem c1768tlr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tlr.values = true := by
  decide +kernel
theorem c1768tl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c1768tll c1768tlr (by decide +kernel) c1768tll_closed c1768tlr_closed
theorem c1768trl_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768trl.values = true := by
  decide +kernel
theorem c1768trr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768trr.values = true := by
  decide +kernel
theorem c1768tr_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1768trl c1768trr (by decide +kernel) c1768trl_closed c1768trr_closed
theorem c1768t_closed : every (GhostNGram.checkLocal c1768M c1768S 1) c1768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1768tl c1768tr (by decide +kernel) c1768tl_closed c1768tr_closed
noncomputable def c1768 : VerifiedNonhalting4 := ⟨c1768M,
  GhostNGram.check_neverHalts c1768M c1768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1768t_closed)⟩
noncomputable def c1769M : Machine 4 := unpackMachine4 11119361397
noncomputable def c1769tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c80c10f04032f330fcc00c00f03333fcc
noncomputable def c1769tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0cf8f3efcf8c3ef3cbff200fbc3e
noncomputable def c1769tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c1769tll c1769tlr
noncomputable def c1769trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fccccf3f3cfc330ffbffe30ccf33
noncomputable def c1769trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f303fc0f0c3ff0f
noncomputable def c1769tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1769trl c1769trr
noncomputable def c1769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1769tl c1769tr
noncomputable def c1769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1769t⟩
theorem c1769tll_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tll.values = true := by
  decide +kernel
theorem c1769tlr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tlr.values = true := by
  decide +kernel
theorem c1769tl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c1769tll c1769tlr (by decide +kernel) c1769tll_closed c1769tlr_closed
theorem c1769trl_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769trl.values = true := by
  decide +kernel
theorem c1769trr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769trr.values = true := by
  decide +kernel
theorem c1769tr_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1769trl c1769trr (by decide +kernel) c1769trl_closed c1769trr_closed
theorem c1769t_closed : every (GhostNGram.checkLocal c1769M c1769S 1) c1769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1769tl c1769tr (by decide +kernel) c1769tl_closed c1769tr_closed
noncomputable def c1769 : VerifiedNonhalting4 := ⟨c1769M,
  GhostNGram.check_neverHalts c1769M c1769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1769t_closed)⟩
noncomputable def c1770M : Machine 4 := unpackMachine4 16239361397
noncomputable def c1770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fccfc03ec0f8c33c304cc100c0ccc0307c32
noncomputable def c1770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1770t⟩
theorem c1770t_closed : every (GhostNGram.checkLocal c1770M c1770S 1) c1770t.values = true := by
  decide +kernel
noncomputable def c1770 : VerifiedNonhalting4 := ⟨c1770M,
  GhostNGram.check_neverHalts c1770M c1770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1770t_closed)⟩
noncomputable def c1771M : Machine 4 := unpackMachine4 21359361397
noncomputable def c1771tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04fccff300c13333ccc00c00f003303cc
noncomputable def c1771tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbc3e0cfbf3e3fcbff2fcc8cf2f3c803e
noncomputable def c1771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1771tll c1771tlr
noncomputable def c1771trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcff3333cfcf3f0cc3330ffbffe30ccf33
noncomputable def c1771trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f30ffc3f0cfff3f
noncomputable def c1771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1771trl c1771trr
noncomputable def c1771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1771tl c1771tr
noncomputable def c1771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1771t⟩
theorem c1771tll_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tll.values = true := by
  decide +kernel
theorem c1771tlr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tlr.values = true := by
  decide +kernel
theorem c1771tl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1771tll c1771tlr (by decide +kernel) c1771tll_closed c1771tlr_closed
theorem c1771trl_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771trl.values = true := by
  decide +kernel
theorem c1771trr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771trr.values = true := by
  decide +kernel
theorem c1771tr_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1771trl c1771trr (by decide +kernel) c1771trl_closed c1771trr_closed
theorem c1771t_closed : every (GhostNGram.checkLocal c1771M c1771S 1) c1771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1771tl c1771tr (by decide +kernel) c1771tl_closed c1771tr_closed
noncomputable def c1771 : VerifiedNonhalting4 := ⟨c1771M,
  GhostNGram.check_neverHalts c1771M c1771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1771t_closed)⟩
noncomputable def c1772M : Machine 4 := unpackMachine4 23919361397
noncomputable def c1772tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc80c10f07c32f330fcc00c03f03333fcc
noncomputable def c1772tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfefcf80fe33fbc3ef3cbff200f833e
noncomputable def c1772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1772tll c1772tlr
noncomputable def c1772trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fccccf3f3cfc333ffbffe30ccf33
noncomputable def c1772trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3f30ffc3f0cfff3f
noncomputable def c1772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1772trl c1772trr
noncomputable def c1772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c1772tl c1772tr
noncomputable def c1772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1772t⟩
theorem c1772tll_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tll.values = true := by
  decide +kernel
theorem c1772tlr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tlr.values = true := by
  decide +kernel
theorem c1772tl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1772tll c1772tlr (by decide +kernel) c1772tll_closed c1772tlr_closed
theorem c1772trl_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772trl.values = true := by
  decide +kernel
theorem c1772trr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772trr.values = true := by
  decide +kernel
theorem c1772tr_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1772trl c1772trr (by decide +kernel) c1772trl_closed c1772trr_closed
theorem c1772t_closed : every (GhostNGram.checkLocal c1772M c1772S 1) c1772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c1772tl c1772tr (by decide +kernel) c1772tl_closed c1772tr_closed
noncomputable def c1772 : VerifiedNonhalting4 := ⟨c1772M,
  GhostNGram.check_neverHalts c1772M c1772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1772t_closed)⟩
noncomputable def c1773M : Machine 4 := unpackMachine4 879425437
noncomputable def c1773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c320304ccdf334cfc00c3c30f0f3cfc
noncomputable def c1773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333cff3ef0f833e3cf8c33
noncomputable def c1773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1773tl c1773tr
noncomputable def c1773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1773t⟩
theorem c1773tl_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tl.values = true := by
  decide +kernel
theorem c1773tr_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773tr.values = true := by
  decide +kernel
theorem c1773t_closed : every (GhostNGram.checkLocal c1773M c1773S 1) c1773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1773tl c1773tr (by decide +kernel) c1773tl_closed c1773tr_closed
noncomputable def c1773 : VerifiedNonhalting4 := ⟨c1773M,
  GhostNGram.check_neverHalts c1773M c1773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1773t_closed)⟩
noncomputable def c1774M : Machine 4 := unpackMachine4 879457437
noncomputable def c1774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133f3cfcf007cf000c3c3033c3c3c
noncomputable def c1774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c0cbc3200f8ffd33f7cfd0ff7ffd
noncomputable def c1774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1774tl c1774tr
noncomputable def c1774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1774t⟩
theorem c1774tl_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tl.values = true := by
  decide +kernel
theorem c1774tr_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774tr.values = true := by
  decide +kernel
theorem c1774t_closed : every (GhostNGram.checkLocal c1774M c1774S 1) c1774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1774tl c1774tr (by decide +kernel) c1774tl_closed c1774tr_closed
noncomputable def c1774 : VerifiedNonhalting4 := ⟨c1774M,
  GhostNGram.check_neverHalts c1774M c1774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1774t_closed)⟩
noncomputable def c1775M : Machine 4 := unpackMachine4 879489437
noncomputable def c1775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c33f3f40c133f7c323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c1775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1775t⟩
theorem c1775t_closed : every (GhostNGram.checkLocal c1775M c1775S 1) c1775t.values = true := by
  decide +kernel
noncomputable def c1775 : VerifiedNonhalting4 := ⟨c1775M,
  GhostNGram.check_neverHalts c1775M c1775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1775t_closed)⟩
noncomputable def c1776M : Machine 4 := unpackMachine4 879449457
noncomputable def c1776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc133f3cfcf007cf000c3c3033c3c3c
noncomputable def c1776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33c0cbc3200f8ffd33f7cfd0ff7ffd
noncomputable def c1776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1776tl c1776tr
noncomputable def c1776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1776t⟩
theorem c1776tl_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tl.values = true := by
  decide +kernel
theorem c1776tr_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776tr.values = true := by
  decide +kernel
theorem c1776t_closed : every (GhostNGram.checkLocal c1776M c1776S 1) c1776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1776tl c1776tr (by decide +kernel) c1776tl_closed c1776tr_closed
noncomputable def c1776 : VerifiedNonhalting4 := ⟨c1776M,
  GhostNGram.check_neverHalts c1776M c1776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1776t_closed)⟩
noncomputable def c1777M : Machine 4 := unpackMachine4 879457457
noncomputable def c1777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c010304cfc00c0cf0f3c3cfc
noncomputable def c1777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cfc3200fbffdf3f43fd3ff7032
noncomputable def c1777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1777tl c1777tr
noncomputable def c1777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1777t⟩
theorem c1777tl_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tl.values = true := by
  decide +kernel
theorem c1777tr_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777tr.values = true := by
  decide +kernel
theorem c1777t_closed : every (GhostNGram.checkLocal c1777M c1777S 1) c1777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1777tl c1777tr (by decide +kernel) c1777tl_closed c1777tr_closed
noncomputable def c1777 : VerifiedNonhalting4 := ⟨c1777M,
  GhostNGram.check_neverHalts c1777M c1777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1777t_closed)⟩
noncomputable def c1778M : Machine 4 := unpackMachine4 3439361497
noncomputable def c1778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf040c1c3043c133f3cfc00c00f0c3c3001
noncomputable def c1778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc3f8c33303c03eff04032f0c80fe
noncomputable def c1778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1778tl c1778tr
noncomputable def c1778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1778t⟩
theorem c1778tl_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tl.values = true := by
  decide +kernel
theorem c1778tr_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778tr.values = true := by
  decide +kernel
theorem c1778t_closed : every (GhostNGram.checkLocal c1778M c1778S 1) c1778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1778tl c1778tr (by decide +kernel) c1778tl_closed c1778tr_closed
noncomputable def c1778 : VerifiedNonhalting4 := ⟨c1778M,
  GhostNGram.check_neverHalts c1778M c1778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1778t_closed)⟩
noncomputable def c1779M : Machine 4 := unpackMachine4 5999361537
noncomputable def c1779tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc2d87adf0c59859eb7c3122d87adf0c40459eb7c310000000c804000566f2015e167adf0c70b600f5bc0000803d66b08b600f5bc05b20001ea90000000018000007acde400458007aa46320001ea916c600f5bc0
noncomputable def c1779tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x8b600076575e16001d95d98580076575b18000207d8c80000483c2d8000207c04580f564f0116000120f0bc00f55de5b3003d57780021eb35be64120000e08002000058e22f003d57796c80000483
noncomputable def c1779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 598208414594) c1779tl c1779tr
noncomputable def c1779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1ea7acc0038000), (unpackWindows 13 3 5 0x2d98c2f045e18c82d905b1985b08b6330b5e16022c0020000), c1779t⟩
theorem c1779tl_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tl.values = true := by
  decide +kernel
theorem c1779tr_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779tr.values = true := by
  decide +kernel
theorem c1779t_closed : every (GhostNGram.checkLocal c1779M c1779S 2) c1779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 598208414594) c1779tl c1779tr (by decide +kernel) c1779tl_closed c1779tr_closed
noncomputable def c1779 : VerifiedNonhalting4 := ⟨c1779M,
  GhostNGram.check_neverHalts c1779M c1779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1779t_closed)⟩
noncomputable def c1780M : Machine 4 := unpackMachine4 8559361537
noncomputable def c1780tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc33f033c3cf3f3c00f0c3c00c00f00fc3c3c
noncomputable def c1780tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbf32f3cbff203043c10ff0ffcfff3c32
noncomputable def c1780tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c1780tll c1780tlr
noncomputable def c1780trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3333ccc33f0ccf33f3f83fe0cfbf3e03fbffe
noncomputable def c1780trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcff03cf0f3fcfff3303ff0f
noncomputable def c1780tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c1780trl c1780trr
noncomputable def c1780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1780tl c1780tr
noncomputable def c1780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1780t⟩
theorem c1780tll_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tll.values = true := by
  decide +kernel
theorem c1780tlr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tlr.values = true := by
  decide +kernel
theorem c1780tl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c1780tll c1780tlr (by decide +kernel) c1780tll_closed c1780tlr_closed
theorem c1780trl_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780trl.values = true := by
  decide +kernel
theorem c1780trr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780trr.values = true := by
  decide +kernel
theorem c1780tr_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c1780trl c1780trr (by decide +kernel) c1780trl_closed c1780trr_closed
theorem c1780t_closed : every (GhostNGram.checkLocal c1780M c1780S 1) c1780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1780tl c1780tr (by decide +kernel) c1780tl_closed c1780tr_closed
noncomputable def c1780 : VerifiedNonhalting4 := ⟨c1780M,
  GhostNGram.check_neverHalts c1780M c1780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1780t_closed)⟩
noncomputable def c1781M : Machine 4 := unpackMachine4 11119361537
noncomputable def c1781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf833e3cf8c3ef0c803ef0f80c13ff3ffcf3f00300fc0cfc0ff03c1
noncomputable def c1781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcff03fff3303cccff3cfc3333cfffef3f83fe30ccff3
noncomputable def c1781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1781tl c1781tr
noncomputable def c1781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1781t⟩
theorem c1781tl_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tl.values = true := by
  decide +kernel
theorem c1781tr_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781tr.values = true := by
  decide +kernel
theorem c1781t_closed : every (GhostNGram.checkLocal c1781M c1781S 1) c1781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1781tl c1781tr (by decide +kernel) c1781tl_closed c1781tr_closed
noncomputable def c1781 : VerifiedNonhalting4 := ⟨c1781M,
  GhostNGram.check_neverHalts c1781M c1781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1781t_closed)⟩
noncomputable def c1782M : Machine 4 := unpackMachine4 12399361537
noncomputable def c1782tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf04ffcfff00c133f3cfc00c03f003f03fc
noncomputable def c1782tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fbc3e0cfbf3ef3cbff2f0c8f32fcc803e
noncomputable def c1782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1782tll c1782tlr
noncomputable def c1782trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcff3333cfcf330cfc330ffbffe00ccf33
noncomputable def c1782trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf0c3cf0f003cc0ff03ff0f
noncomputable def c1782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1782trl c1782trr
noncomputable def c1782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1782tl c1782tr
noncomputable def c1782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1782t⟩
theorem c1782tll_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tll.values = true := by
  decide +kernel
theorem c1782tlr_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tlr.values = true := by
  decide +kernel
theorem c1782tl_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1782tll c1782tlr (by decide +kernel) c1782tll_closed c1782tlr_closed
theorem c1782trl_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782trl.values = true := by
  decide +kernel
theorem c1782trr_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782trr.values = true := by
  decide +kernel
theorem c1782tr_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1782trl c1782trr (by decide +kernel) c1782trl_closed c1782trr_closed
theorem c1782t_closed : every (GhostNGram.checkLocal c1782M c1782S 1) c1782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1782tl c1782tr (by decide +kernel) c1782tl_closed c1782tr_closed
noncomputable def c1782 : VerifiedNonhalting4 := ⟨c1782M,
  GhostNGram.check_neverHalts c1782M c1782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1782t_closed)⟩
noncomputable def c1783M : Machine 4 := unpackMachine4 14959361537
noncomputable def c1783tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff033fc3cff00ffc0c3f0f0fc000c00ff03c0f003fc
noncomputable def c1783tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30330c3fc33ff000f803fe003040fc13c0c80ffe
noncomputable def c1783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c1783tl c1783tr
noncomputable def c1783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1783t⟩
theorem c1783tl_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783tl.values = true := by
  decide +kernel
theorem c1783tr_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783tr.values = true := by
  decide +kernel
theorem c1783t_closed : every (GhostNGram.checkLocal c1783M c1783S 2) c1783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c1783tl c1783tr (by decide +kernel) c1783tl_closed c1783tr_closed
noncomputable def c1783 : VerifiedNonhalting4 := ⟨c1783M,
  GhostNGram.check_neverHalts c1783M c1783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1783t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
