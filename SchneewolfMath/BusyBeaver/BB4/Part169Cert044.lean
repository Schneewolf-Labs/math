import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c1815M : Machine 4 := unpackMachine4 396789537
noncomputable def c1815tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf100cf00f3c003c43f30000c0333003cc00cf0
noncomputable def c1815tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcb0cf2333cb00f2033f70032300c8c0f2
noncomputable def c1815tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1815tll c1815tlr
noncomputable def c1815trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0e30c38330e33c38c00e30fcb0ff233fc8300e
noncomputable def c1815trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c0fc333f0cc3c30f338c0c30c30c33c3
noncomputable def c1815tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1815trl c1815trr
noncomputable def c1815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c1815tl c1815tr
noncomputable def c1815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1815t⟩
theorem c1815tll_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tll.values = true := by
  decide +kernel
theorem c1815tlr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tlr.values = true := by
  decide +kernel
theorem c1815tl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1815tll c1815tlr (by decide +kernel) c1815tll_closed c1815tlr_closed
theorem c1815trl_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trl.values = true := by
  decide +kernel
theorem c1815trr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815trr.values = true := by
  decide +kernel
theorem c1815tr_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1815trl c1815trr (by decide +kernel) c1815trl_closed c1815trr_closed
theorem c1815t_closed : every (GhostNGram.checkLocal c1815M c1815S 2) c1815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c1815tl c1815tr (by decide +kernel) c1815tl_closed c1815tr_closed
noncomputable def c1815 : VerifiedNonhalting4 := ⟨c1815M,
  GhostNGram.check_neverHalts c1815M c1815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1815t_closed)⟩
noncomputable def c1816M : Machine 4 := unpackMachine4 396797537
noncomputable def c1816tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf100cf00f3c003c43f30000c0333003cc00cf0
noncomputable def c1816tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0fcb0cf2333cb00f2033f70032300c8c0f2
noncomputable def c1816tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1816tll c1816tlr
noncomputable def c1816trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc38330e33c38300ec3fc8cff230038c30e
noncomputable def c1816trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0c33c333f0c03c30f338c0c30c30cc3c3
noncomputable def c1816tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c1816trl c1816trr
noncomputable def c1816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1816tl c1816tr
noncomputable def c1816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c1816t⟩
theorem c1816tll_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tll.values = true := by
  decide +kernel
theorem c1816tlr_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tlr.values = true := by
  decide +kernel
theorem c1816tl_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1816tll c1816tlr (by decide +kernel) c1816tll_closed c1816tlr_closed
theorem c1816trl_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816trl.values = true := by
  decide +kernel
theorem c1816trr_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816trr.values = true := by
  decide +kernel
theorem c1816tr_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c1816trl c1816trr (by decide +kernel) c1816trl_closed c1816trr_closed
theorem c1816t_closed : every (GhostNGram.checkLocal c1816M c1816S 2) c1816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1816tl c1816tr (by decide +kernel) c1816tl_closed c1816tr_closed
noncomputable def c1816 : VerifiedNonhalting4 := ⟨c1816M,
  GhostNGram.check_neverHalts c1816M c1816S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1816t_closed)⟩
noncomputable def c1817M : Machine 4 := unpackMachine4 396645557
noncomputable def c1817t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f3f23038f0ec0cb33200c033c03c70f2
noncomputable def c1817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1817t⟩
theorem c1817t_closed : every (GhostNGram.checkLocal c1817M c1817S 1) c1817t.values = true := by
  decide +kernel
noncomputable def c1817 : VerifiedNonhalting4 := ⟨c1817M,
  GhostNGram.check_neverHalts c1817M c1817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1817t_closed)⟩
noncomputable def c1818M : Machine 4 := unpackMachine4 396645577
noncomputable def c1818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc33c3b3f23038cc303cb032ccc833c00c033003c70f2
noncomputable def c1818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1818t⟩
theorem c1818t_closed : every (GhostNGram.checkLocal c1818M c1818S 1) c1818t.values = true := by
  decide +kernel
noncomputable def c1818 : VerifiedNonhalting4 := ⟨c1818M,
  GhostNGram.check_neverHalts c1818M c1818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1818t_closed)⟩
noncomputable def c1819M : Machine 4 := unpackMachine4 396645597
noncomputable def c1819t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc33f0cf0ecfc8c0e030f032ccc833c00c033003c70f2
noncomputable def c1819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1819t⟩
theorem c1819t_closed : every (GhostNGram.checkLocal c1819M c1819S 1) c1819t.values = true := by
  decide +kernel
noncomputable def c1819 : VerifiedNonhalting4 := ⟨c1819M,
  GhostNGram.check_neverHalts c1819M c1819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1819t_closed)⟩
noncomputable def c1820M : Machine 4 := unpackMachine4 460661217
noncomputable def c1820t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x3038cc30c3403003c7032
noncomputable def c1820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1820t⟩
theorem c1820t_closed : every (GhostNGram.checkLocal c1820M c1820S 1) c1820t.values = true := by
  decide +kernel
noncomputable def c1820 : VerifiedNonhalting4 := ⟨c1820M,
  GhostNGram.check_neverHalts c1820M c1820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1820t_closed)⟩
noncomputable def c1821M : Machine 4 := unpackMachine4 8140669217
noncomputable def c1821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c0cb33203c80f100c03300cc430d
noncomputable def c1821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330c3c33f0cc0e0fcb3f23fc8f0e
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1821t⟩
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tl.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821tr.values = true := by
  decide +kernel
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 1) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 20940669217
noncomputable def c1822tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad507cb67a0b541f2d9e845507cb67a2a8d1f2d9c000000000600000672d1802a347cb67000541f2d9e8
noncomputable def c1822tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d6b96cea84a8ae5b3aa1aa2b96cea84002e5b3aa10001968ca040001f2e281000003d945405ae5b3aa1
noncomputable def c1822tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c1822tlll c1822tllr
noncomputable def c1822tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xad5196ceba4b5465b3ae9455196ceba6a8d00f6ac1ad6b96cea851a800f6ac12a3403dab0405465b3ae9
noncomputable def c1822tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15003e74db508000081e46a000020780029f2d40e84200000e0b5080000382000a0001038002e72d40e
noncomputable def c1822tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548579202) c1822tlrl c1822tlrr
noncomputable def c1822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192631155361) c1822tll c1822tlr
noncomputable def c1822trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16a7cb513ab541f39d36000a03e72e8b541f39d36455003e74dab5400f9d3601507ce74d91541f39d36
noncomputable def c1822trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2d6b9cb5138a8ae72d44eaa2b9cb513ab5a9f2d44eaa2a7cb5138b5a9f2d44e456a7cb513805ae72d44e
noncomputable def c1822trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724405769294) c1822trll c1822trlr
noncomputable def c1822trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2a3403e6198a8d0007866aa34001e1991aa8007cdaad6b9cb51380050007cdad42a001f3691a80007866
noncomputable def c1822trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xaa3403e5b5d1a800f96d72a3403e5b5f5080007b4300007ce5a5c0028007b23000003e5cad1a80007b43
noncomputable def c1822trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2924068444262) c1822trrl c1822trrr
noncomputable def c1822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1192632702030) c1822trl c1822trr
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778463845686) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xf9c80f9ce5a7cb40038000), (unpackWindows 16 3 5 0xaa34546ab5aa2b52d6b5454a8a80b546a1a842b5422a82d5002a00028000), c1822t⟩
theorem c1822tlll_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tlll.values = true := by
  decide +kernel
theorem c1822tllr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tllr.values = true := by
  decide +kernel
theorem c1822tll_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c1822tlll c1822tllr (by decide +kernel) c1822tlll_closed c1822tllr_closed
theorem c1822tlrl_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tlrl.values = true := by
  decide +kernel
theorem c1822tlrr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tlrr.values = true := by
  decide +kernel
theorem c1822tlr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548579202) c1822tlrl c1822tlrr (by decide +kernel) c1822tlrl_closed c1822tlrr_closed
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192631155361) c1822tll c1822tlr (by decide +kernel) c1822tll_closed c1822tlr_closed
theorem c1822trll_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822trll.values = true := by
  decide +kernel
theorem c1822trlr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822trlr.values = true := by
  decide +kernel
theorem c1822trl_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724405769294) c1822trll c1822trlr (by decide +kernel) c1822trll_closed c1822trlr_closed
theorem c1822trrl_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822trrl.values = true := by
  decide +kernel
theorem c1822trrr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822trrr.values = true := by
  decide +kernel
theorem c1822trr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2924068444262) c1822trrl c1822trrr (by decide +kernel) c1822trrl_closed c1822trrr_closed
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1192632702030) c1822trl c1822trr (by decide +kernel) c1822trl_closed c1822trr_closed
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778463845686) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 8140677217
noncomputable def c1823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0cb332c3c80f100c03300cc430d
noncomputable def c1823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3c33f0c0c33fc8c0e3c38cc3
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1823t⟩
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tl.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823tr.values = true := by
  decide +kernel
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 1) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 20940677217
noncomputable def c1824tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff00ffc33ff03ffc0cff0000c00ff0c3fc3cff0
noncomputable def c1824tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fc40ff1c3fc400f1c0cc4c331f0cc700f1
noncomputable def c1824tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c1824tlll c1824tllr
noncomputable def c1824tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcdc0c34c30df0c37fff10ffc73ff13ffc4030d
noncomputable def c1824tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cbffcd000cb3fcd33f37cfcd0ff34ffcd
noncomputable def c1824tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200653) c1824tlrl c1824tlrr
noncomputable def c1824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c1824tll c1824tlr
noncomputable def c1824trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cec0338c0cef0338300ecc3c8000ec003800ce
noncomputable def c1824trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f3bf3ce03f3b33ce30f3bc3ce0cf38f3ce
noncomputable def c1824trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197582) c1824trll c1824trlr
noncomputable def c1824trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30c00c3c030cffcef3f383fcecff3bffce
noncomputable def c1824trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fff0fff33fffc3ff00fff03ff30ffc0fff
noncomputable def c1824trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209091) c1824trrl c1824trrr
noncomputable def c1824tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c1824trl c1824trr
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c1824t⟩
theorem c1824tlll_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tlll.values = true := by
  decide +kernel
theorem c1824tllr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tllr.values = true := by
  decide +kernel
theorem c1824tll_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c1824tlll c1824tllr (by decide +kernel) c1824tlll_closed c1824tllr_closed
theorem c1824tlrl_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tlrl.values = true := by
  decide +kernel
theorem c1824tlrr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tlrr.values = true := by
  decide +kernel
theorem c1824tlr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200653) c1824tlrl c1824tlrr (by decide +kernel) c1824tlrl_closed c1824tlrr_closed
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c1824tll c1824tlr (by decide +kernel) c1824tll_closed c1824tlr_closed
theorem c1824trll_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824trll.values = true := by
  decide +kernel
theorem c1824trlr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824trlr.values = true := by
  decide +kernel
theorem c1824trl_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197582) c1824trll c1824trlr (by decide +kernel) c1824trll_closed c1824trlr_closed
theorem c1824trrl_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824trrl.values = true := by
  decide +kernel
theorem c1824trrr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824trrr.values = true := by
  decide +kernel
theorem c1824trr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209091) c1824trrl c1824trrr (by decide +kernel) c1824trrl_closed c1824trrr_closed
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c1824trl c1824trr (by decide +kernel) c1824trl_closed c1824trr_closed
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 460693217
noncomputable def c1825t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc33f0f3f23038f0ec0cb33200c00f10c370f2
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1825t⟩
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 1) c1825t.values = true := by
  decide +kernel
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 8140701217
noncomputable def c1826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x33ccc33f0cc0ec3cb3f23c3b332c0c8c3203c40300cc00310c34f32
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1826t⟩
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 1) c1826t.values = true := by
  decide +kernel
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 20940701217
noncomputable def c1827tllll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x4551a01f2d9c0d411a01f2d9c02d51a01f2d9c0000053e72d9a00000000000180000006cded180000003d9ed1800151a01f2d9c0
noncomputable def c1827tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xd42a801f2d9e8822a801f2d9e8aa2a801f2d9e8016a801f2d9e8ad51a01f2d9c0000a801f2d9e846a0801f2d9e82a2a801f2d9e8
noncomputable def c1827tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2345370003888576) c1827tllll c1827tlllr
noncomputable def c1827tllrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x1eca28100000b3da328100000cb66a2810000000003281456a801f2d9e8856a801f2d9e8ad6a801f2d9e8000009bda3281
noncomputable def c1827tllrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xd41153e5b3aa1000b53e5b3aa1015153e5b3aa1823503e5b3aa100000000f6515000053e5b3aa12a3503e5b3aa1aa3503e5b3aa1
noncomputable def c1827tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3462083861) c1827tllrl c1827tllrr
noncomputable def c1827tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 798967028963816) c1827tlll c1827tllr
noncomputable def c1827tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xaa2b53e5b3aa12a2b53e5b3aa1822b53e5b3aa146a153e5b3aa1455153e5b3aa1855153e5b3aa1ad5153e5b3aa1016b53e5b3aa1
noncomputable def c1827tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x151a000f6ac182350000f6ac1aa350000f6ac1ad6b53e5b3aa12d6b53e5b3aa1456b53e5b3aa1856b53e5b3aa12a350000f6ac1
noncomputable def c1827tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3732520899918497) c1827tlrll c1827tlrlr
noncomputable def c1827tlrrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2a2a83e5b3ae946a083e5b3ae9016a83e5b3ae9ad51a000f6ac12d51a000f6ac14551a000f6ac18551a000f6ac1000a83e5b3ae9
noncomputable def c1827tlrrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xa800000382ad6a83e5b3ae9000a801f36ae9456a83e5b3ae9aa2a83e5b3ae9d42a83e5b3ae92d6a83e5b3ae9856a83e5b3ae9
noncomputable def c1827tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2289905809701609) c1827tlrrl c1827tlrrr
noncomputable def c1827tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3730754623204033) c1827tlrl c1827tlrr
noncomputable def c1827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 797237170616993) c1827tll c1827tlr
noncomputable def c1827trlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x5000f67aaaa3500000081e00005ce5b37aa000053d9ed40e46a1000000382000050000040e000056cded40e46a100000081e
noncomputable def c1827trllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x456a8000f9d36d42a8000f9d362d6a8000f9d36822a8000f9d36000a801ecfd36016a8000f9d362a2a8000f9d36aa2a8000f9d36
noncomputable def c1827trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 724967030070) c1827trlll c1827trllr
noncomputable def c1827trlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x2d51501f2d44e0151501f2d44ed411501f2d44e0151a000f683ead6a8000f9d3646a0801f39d360151ace5b383e000b501f2d44e
noncomputable def c1827trlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xd42b501f2d44e822b501f2d44eaa2b501f2d44e016b501f2d44e8551501f2d44ead51501f2d44e46a1501f2d44e2a2b501f2d44e
noncomputable def c1827trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1219448622208078) c1827trlrl c1827trlrr
noncomputable def c1827trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2347079369202998) c1827trll c1827trlr
noncomputable def c1827trrll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x8235500007cda46a1500007cda2a35500007cda2a3503e72d44e456b501f2d44e856b501f2d44ead6b501f2d44e2a35000007cda
noncomputable def c1827trrlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xcb66f697ad51a00007866d411a000f98664551a0000786601515000f9cda82350000078662d51a000078668551a00007866
noncomputable def c1827trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2994335234686170) c1827trrll c1827trrlr
noncomputable def c1827trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xa801f396d78551a000f96d7ad51a000f96d72d51a000f96d70151a000f96d7d411a000f96d74551a000f96d782350000f96d70151a000f9b432a350000f96d78235000007b430000500007b2346a1000007b432a35000007b43aa35000007b43aa350000f96d7
noncomputable def c1827trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 32306839) c1827trrl c1827trrr
noncomputable def c1827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 799022863537230) c1827trl c1827trr
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3731811184149378) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 4 5 0x1f39000f9000f6ce5b301ecfcb66f3e72d01f2d3d9ed6cded0000700000), (unpackWindows 40 4 5 0xad51a8551a4551a2d51ad411a0151aad6b5856b5456b52d6b5d42b5aa2b5822b52a2b5016b546a15ad51585515455152d515d411501515000b5aa350823502a35046a10ad6a8856a8456a82d6a8d42a8aa2a8822a82a2a8016a846a08000a80000500000), c1827t⟩
theorem c1827tllll_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tllll.values = true := by
  decide +kernel
theorem c1827tlllr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tlllr.values = true := by
  decide +kernel
theorem c1827tlll_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2345370003888576) c1827tllll c1827tlllr (by decide +kernel) c1827tllll_closed c1827tlllr_closed
theorem c1827tllrl_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tllrl.values = true := by
  decide +kernel
theorem c1827tllrr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tllrr.values = true := by
  decide +kernel
theorem c1827tllr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3462083861) c1827tllrl c1827tllrr (by decide +kernel) c1827tllrl_closed c1827tllrr_closed
theorem c1827tll_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 798967028963816) c1827tlll c1827tllr (by decide +kernel) c1827tlll_closed c1827tllr_closed
theorem c1827tlrll_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tlrll.values = true := by
  decide +kernel
theorem c1827tlrlr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tlrlr.values = true := by
  decide +kernel
theorem c1827tlrl_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3732520899918497) c1827tlrll c1827tlrlr (by decide +kernel) c1827tlrll_closed c1827tlrlr_closed
theorem c1827tlrrl_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tlrrl.values = true := by
  decide +kernel
theorem c1827tlrrr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tlrrr.values = true := by
  decide +kernel
theorem c1827tlrr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2289905809701609) c1827tlrrl c1827tlrrr (by decide +kernel) c1827tlrrl_closed c1827tlrrr_closed
theorem c1827tlr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3730754623204033) c1827tlrl c1827tlrr (by decide +kernel) c1827tlrl_closed c1827tlrr_closed
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 797237170616993) c1827tll c1827tlr (by decide +kernel) c1827tll_closed c1827tlr_closed
theorem c1827trlll_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trlll.values = true := by
  decide +kernel
theorem c1827trllr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trllr.values = true := by
  decide +kernel
theorem c1827trll_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 724967030070) c1827trlll c1827trllr (by decide +kernel) c1827trlll_closed c1827trllr_closed
theorem c1827trlrl_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trlrl.values = true := by
  decide +kernel
theorem c1827trlrr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trlrr.values = true := by
  decide +kernel
theorem c1827trlr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1219448622208078) c1827trlrl c1827trlrr (by decide +kernel) c1827trlrl_closed c1827trlrr_closed
theorem c1827trl_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2347079369202998) c1827trll c1827trlr (by decide +kernel) c1827trll_closed c1827trlr_closed
theorem c1827trrll_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trrll.values = true := by
  decide +kernel
theorem c1827trrlr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trrlr.values = true := by
  decide +kernel
theorem c1827trrl_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2994335234686170) c1827trrll c1827trrlr (by decide +kernel) c1827trrll_closed c1827trrlr_closed
theorem c1827trrr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trrr.values = true := by
  decide +kernel
theorem c1827trr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 32306839) c1827trrl c1827trrr (by decide +kernel) c1827trrl_closed c1827trrr_closed
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 799022863537230) c1827trl c1827trr (by decide +kernel) c1827trl_closed c1827trr_closed
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 3) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3731811184149378) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 8140709217
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f200cb032ccc80f100c03300cc430d
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccc33f0cf0ecfc8ff230380c3
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 1) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 20940709217
noncomputable def c1829tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x556f6faf055d51dbebc2f75476faf001551dbebc15751f6faf0bdd47dbebc0b75476faf001547dbebc0aae476fac8bab91dbeb20aae1f6fac8000000006000001f6f180bab87dbeb20b751f6faf0
noncomputable def c1829tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xaae00f8bc9bdefb7d6ea55c900f8bc92defb7d6ea4aabedf5ba9baafb7d6ea557bedf5ba9000bb7d6ea400030e8281000003e1854000000328155d5bdbebc2f756f6faf00001b78ca0405bedf5ba9
noncomputable def c1829tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 787438041840) c1829tlll c1829tllr
noncomputable def c1829tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x29f6f50e00007c30e08002800050e94a40000e0af756df5bf101540000e0b92900003822dd5b7d6fc6eae1f78bc90155b7d6fc6eae6238bc9572588e2f24aae6238bc92ab87de2f255756df5bf1
noncomputable def c1829tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x157530fbe3e0154c3ef8f8b7530fbe3e55d403ef8f805500fbe3e2dd403ef8faf7500fbe3e94a403e22c95c91f0c91e000b861f6895c9000091e000bbdbd43b929000091ee4a47c3247b92900f88b2
noncomputable def c1829tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745993486) c1829tlrl c1829tlrr
noncomputable def c1829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3207804718025) c1829tll c1829tlr
noncomputable def c1829trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2f7b9f6f5562dee7dbd55957b9f6f5562aae7dbd5595c900f8946016e7dbd55aeab9f6f55655d47def8f80551f7be3e2dd47def8f9575623be3e015588ef8f8b75623be3ebdd588ef8faf751f7be3e
noncomputable def c1829trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x392b9f11de2e4ae001f7895cb8007de2bdefbdbd558b7bef6f55655efbdbd55b9290007de22aafbdbd55af7bc76f556016fbdbd558b7bc76f5562aaf1dbd55aeabc76f55655ef1dbd55aeabef6f556
noncomputable def c1829trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24636749142) c1829trll c1829trlr
noncomputable def c1829trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x61874032ab8c3ee5baeae30fb96e2ab803ee5b8aae1f1196ebab87c465baeae00fb96e2ab9861e5baeae000796e5725861e5b95c9000796e572e03ef7895cbb0fbde22ab8001e5baeae618796e
noncomputable def c1829trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ab87dedf7eeae1f7b7df2ab988edf7eeae00fb7df572588edf7eeae623b7df572403edf7d5c91f11c4b572403ef12d5c90007c4b000a001f0af9290007c4be4a47c4712caae00fb7df
noncomputable def c1829trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 51361687) c1829trrl c1829trrr
noncomputable def c1829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1497768205794) c1829trl c1829trr
noncomputable def c1829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3261273718334) c1829tl c1829tr
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x1f7bc476c3ec07d80f83e23bdbe3b79f6f3e19861c0038000), (unpackWindows 16 3 5 0xbab85572f7baaf72def755caab80b75725c94af752aea2dd402a80028000), c1829t⟩
theorem c1829tlll_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tlll.values = true := by
  decide +kernel
theorem c1829tllr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tllr.values = true := by
  decide +kernel
theorem c1829tll_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 787438041840) c1829tlll c1829tllr (by decide +kernel) c1829tlll_closed c1829tllr_closed
theorem c1829tlrl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tlrl.values = true := by
  decide +kernel
theorem c1829tlrr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tlrr.values = true := by
  decide +kernel
theorem c1829tlr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745993486) c1829tlrl c1829tlrr (by decide +kernel) c1829tlrl_closed c1829tlrr_closed
theorem c1829tl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3207804718025) c1829tll c1829tlr (by decide +kernel) c1829tll_closed c1829tlr_closed
theorem c1829trll_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trll.values = true := by
  decide +kernel
theorem c1829trlr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trlr.values = true := by
  decide +kernel
theorem c1829trl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24636749142) c1829trll c1829trlr (by decide +kernel) c1829trll_closed c1829trlr_closed
theorem c1829trrl_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trrl.values = true := by
  decide +kernel
theorem c1829trrr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trrr.values = true := by
  decide +kernel
theorem c1829trr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 51361687) c1829trrl c1829trrr (by decide +kernel) c1829trrl_closed c1829trrr_closed
theorem c1829tr_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1497768205794) c1829trl c1829trr (by decide +kernel) c1829trl_closed c1829trr_closed
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 2) c1829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3261273718334) c1829tl c1829tr (by decide +kernel) c1829tl_closed c1829tr_closed
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 8140717217
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb03230c80f100c033000c430d
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccc33f0cf0ec3cb3f23038003
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 20940717217
noncomputable def c1831tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 9 0x3e18828100000000032810000066de3281000007d58828100005ac76faa8000000000018000000ab36f18000000c336f18000005c476faa8
noncomputable def c1831tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x5dbeacda200005ab36f50e00005c336f50e000aa0000038200000000f8615000aa7d638bf1000aa3e238bf1000050000050e
noncomputable def c1831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2397001237) c1831tll c1831tlr
noncomputable def c1831trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0x155c01f0c96e0155701f11de20155cdbeac96e000aa3e19be3e2ab928edf58b22ab92000f88b2000aa7d59be3e01557dbeb1de2
noncomputable def c1831trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 8 0xaa3e23b7df0155c01f11c4b000aa7d63b7df0000500007c2b0000001f0c403000007d59b797000003e19b7970155cdbeb1c4b
noncomputable def c1831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3689595907) c1831trl c1831trr
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 21507394978) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 4 5 0x3e23b7d63b3e19b7d59b000f88edf501f11dbeb1c476fac76fc336fab36f01f0cdbeac0000700000), (unpackWindows 4 4 5 0x155c000aa0000500000), c1831t⟩
theorem c1831tll_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tll.values = true := by
  decide +kernel
theorem c1831tlr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tlr.values = true := by
  decide +kernel
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2397001237) c1831tll c1831tlr (by decide +kernel) c1831tll_closed c1831tlr_closed
theorem c1831trl_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831trl.values = true := by
  decide +kernel
theorem c1831trr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831trr.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3689595907) c1831trl c1831trr (by decide +kernel) c1831trl_closed c1831trr_closed
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 3) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 21507394978) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 460733237
noncomputable def c1832t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0e330f3fdccf43fdc0c80f1c3c700c00c0cf0333033d
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1832t⟩
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  decide +kernel
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 460733337
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf4fcc03c430c00c0cf03fc0ccc
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0cf0e330f3f2c0cb332c3c8c0e
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 460733357
noncomputable def c1834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30ff703230380f100c0cf0333033d
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1834t⟩
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 1) c1834t.values = true := by
  decide +kernel
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 460733437
noncomputable def c1835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf7cfc03c433df3c3c3c00c3c3033c0cfc
noncomputable def c1835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3c0c8c0e330cffd33f7cfd0ff7ffd
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1835t⟩
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tl.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835tr.values = true := by
  decide +kernel
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 1) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 460733477
noncomputable def c1836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf40f10cf4cfc00c0cf0f3c3cfc
noncomputable def c1836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc0e330f0320ff4ffdfff4c0e
noncomputable def c1836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c1836tl c1836tr
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1836t⟩
theorem c1836tl_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tl.values = true := by
  decide +kernel
theorem c1836tr_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836tr.values = true := by
  decide +kernel
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c1836tl c1836tr (by decide +kernel) c1836tl_closed c1836tr_closed
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 460733557
noncomputable def c1837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc30ff703230380f100c0cf033f033d
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1837t⟩
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 1) c1837t.values = true := by
  decide +kernel
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
