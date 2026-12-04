import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c1821M : Machine 4 := unpackMachine4 7717347597
noncomputable def c1821tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff00cfc0f3f0fcfc3f0f03f3c00330000c3f0303c3c3fcf0
noncomputable def c1821tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3304f0cdfcff3fffc00307ff3cfc3f3f33cfc0f0333c0fcf3fcfc
noncomputable def c1821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1821tll c1821tlr
noncomputable def c1821trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0f8333e0f3c833f20ffc8033203cc83fcd3cf340fcd3ff3430f2
noncomputable def c1821trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3c33c0ccf3f33cfcfe3cff8ff3e03cf83f3e3c3f8fffe
noncomputable def c1821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c1821trl c1821trr
noncomputable def c1821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c1821tl c1821tr
noncomputable def c1821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1821t⟩
theorem c1821tll_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tll.values = true := by
  decide +kernel
theorem c1821tlr_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tlr.values = true := by
  decide +kernel
theorem c1821tl_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1821tll c1821tlr (by decide +kernel) c1821tll_closed c1821tlr_closed
theorem c1821trl_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821trl.values = true := by
  decide +kernel
theorem c1821trr_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821trr.values = true := by
  decide +kernel
theorem c1821tr_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c1821trl c1821trr (by decide +kernel) c1821trl_closed c1821trr_closed
theorem c1821t_closed : every (GhostNGram.checkLocal c1821M c1821S 2) c1821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c1821tl c1821tr (by decide +kernel) c1821tl_closed c1821tr_closed
noncomputable def c1821 : VerifiedNonhalting4 := ⟨c1821M,
  GhostNGram.check_neverHalts c1821M c1821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1821t_closed)⟩
noncomputable def c1822M : Machine 4 := unpackMachine4 20517347597
noncomputable def c1822tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf340fc13c337fffcfcff03ffc00307f0fc0ffc3f03c0cfc00030fc0c0f0f003fc033fc
noncomputable def c1822tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3cffc0fff3fff8f0fe3cff8f0ff0ccf83ff23c0f830f200cc80f320cfc80f3e
noncomputable def c1822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1822tl c1822tr
noncomputable def c1822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1822t⟩
theorem c1822tl_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tl.values = true := by
  decide +kernel
theorem c1822tr_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822tr.values = true := by
  decide +kernel
theorem c1822t_closed : every (GhostNGram.checkLocal c1822M c1822S 2) c1822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1822tl c1822tr (by decide +kernel) c1822tl_closed c1822tr_closed
noncomputable def c1822 : VerifiedNonhalting4 := ⟨c1822M,
  GhostNGram.check_neverHalts c1822M c1822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1822t_closed)⟩
noncomputable def c1823M : Machine 4 := unpackMachine4 1701355217
noncomputable def c1823tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c1fffc000c133fc033f0fcfc03ff0333c3ff30303c00c30000c3f030ff0c0c3f0
noncomputable def c1823tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3c3f0f3fcf8fc3e03cf80f030f3c803320c3c80fcd3c334fccd3ff34f03e
noncomputable def c1823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1823tl c1823tr
noncomputable def c1823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1823t⟩
theorem c1823tl_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tl.values = true := by
  decide +kernel
theorem c1823tr_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823tr.values = true := by
  decide +kernel
theorem c1823t_closed : every (GhostNGram.checkLocal c1823M c1823S 2) c1823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1823tl c1823tr (by decide +kernel) c1823tl_closed c1823tr_closed
noncomputable def c1823 : VerifiedNonhalting4 := ⟨c1823M,
  GhostNGram.check_neverHalts c1823M c1823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1823t_closed)⟩
noncomputable def c1824M : Machine 4 := unpackMachine4 1893355217
noncomputable def c1824tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fc10030433c10ffc3f3f033fc3fff030fc0c0f0333c3fc30000c3f030ffcc033f0
noncomputable def c1824tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f03c0c330f0000c0f3e3fcf80c033c0f830f20f3c8ffcd3f3340fcd00cc8fc3e
noncomputable def c1824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1824tl c1824tr
noncomputable def c1824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c1824t⟩
theorem c1824tl_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tl.values = true := by
  decide +kernel
theorem c1824tr_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824tr.values = true := by
  decide +kernel
theorem c1824t_closed : every (GhostNGram.checkLocal c1824M c1824S 2) c1824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1824tl c1824tr (by decide +kernel) c1824tl_closed c1824tr_closed
noncomputable def c1824 : VerifiedNonhalting4 := ⟨c1824M,
  GhostNGram.check_neverHalts c1824M c1824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1824t_closed)⟩
noncomputable def c1825M : Machine 4 := unpackMachine4 2021355217
noncomputable def c1825t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330f03cf80f330c3c80fcd00cc8f03e0cf043ff000304c0f0000c3f0300cfc0f0cd
noncomputable def c1825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1825t⟩
theorem c1825t_closed : every (GhostNGram.checkLocal c1825M c1825S 2) c1825t.values = true := by
  decide +kernel
noncomputable def c1825 : VerifiedNonhalting4 := ⟨c1825M,
  GhostNGram.check_neverHalts c1825M c1825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1825t_closed)⟩
noncomputable def c1826M : Machine 4 := unpackMachine4 2085355217
noncomputable def c1826t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3c0f3e03ccc30f203f3403323c0f83fc10030433c10cfc00030fc0c0c0f00ffc0f0cd
noncomputable def c1826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1826t⟩
theorem c1826t_closed : every (GhostNGram.checkLocal c1826M c1826S 2) c1826t.values = true := by
  decide +kernel
noncomputable def c1826 : VerifiedNonhalting4 := ⟨c1826M,
  GhostNGram.check_neverHalts c1826M c1826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1826t_closed)⟩
noncomputable def c1827M : Machine 4 := unpackMachine4 2405355217
noncomputable def c1827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcc10cf07fff033fc03ff000304c3f00cfc0c0f0000c3f030333c3f3f0
noncomputable def c1827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f03cf8ff3e03ccc30f20f3c8ffcd3c3340fcd00cc8f03e
noncomputable def c1827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1827tl c1827tr
noncomputable def c1827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1827t⟩
theorem c1827tl_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tl.values = true := by
  decide +kernel
theorem c1827tr_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827tr.values = true := by
  decide +kernel
theorem c1827t_closed : every (GhostNGram.checkLocal c1827M c1827S 2) c1827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1827tl c1827tr (by decide +kernel) c1827tl_closed c1827tr_closed
noncomputable def c1827 : VerifiedNonhalting4 := ⟨c1827M,
  GhostNGram.check_neverHalts c1827M c1827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1827t_closed)⟩
noncomputable def c1828M : Machine 4 := unpackMachine4 2533355217
noncomputable def c1828tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff04f0cd003043ff0fffc033c1fcfc0c3f00cfc0c0f0000c3f030333c0cff0
noncomputable def c1828tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f0fc3c03f303ccc0cf303fccf03e03cf830f23ff3403320f3c8ff3e
noncomputable def c1828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c1828tl c1828tr
noncomputable def c1828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1828t⟩
theorem c1828tl_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828tl.values = true := by
  decide +kernel
theorem c1828tr_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828tr.values = true := by
  decide +kernel
theorem c1828t_closed : every (GhostNGram.checkLocal c1828M c1828S 2) c1828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c1828tl c1828tr (by decide +kernel) c1828tl_closed c1828tr_closed
noncomputable def c1828 : VerifiedNonhalting4 := ⟨c1828M,
  GhostNGram.check_neverHalts c1828M c1828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1828t_closed)⟩
noncomputable def c1829M : Machine 4 := unpackMachine4 2597355217
noncomputable def c1829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0ff3cbf3233cbc3e0cc8ccdf3340c100c3c30c304f32
noncomputable def c1829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1829t⟩
theorem c1829t_closed : every (GhostNGram.checkLocal c1829M c1829S 1) c1829t.values = true := by
  decide +kernel
noncomputable def c1829 : VerifiedNonhalting4 := ⟨c1829M,
  GhostNGram.check_neverHalts c1829M c1829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1829t_closed)⟩
noncomputable def c1830M : Machine 4 := unpackMachine4 3877355217
noncomputable def c1830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c304ccd00c3c300307ccd
noncomputable def c1830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3cc3ec3c8cf2f3cbc3e
noncomputable def c1830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1830tl c1830tr
noncomputable def c1830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1830t⟩
theorem c1830tl_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tl.values = true := by
  decide +kernel
theorem c1830tr_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830tr.values = true := by
  decide +kernel
theorem c1830t_closed : every (GhostNGram.checkLocal c1830M c1830S 1) c1830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1830tl c1830tr (by decide +kernel) c1830tl_closed c1830tr_closed
noncomputable def c1830 : VerifiedNonhalting4 := ⟨c1830M,
  GhostNGram.check_neverHalts c1830M c1830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1830t_closed)⟩
noncomputable def c1831M : Machine 4 := unpackMachine4 5285355217
noncomputable def c1831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320ccb032f33403230cb0c1003400100c3c300304ccd
noncomputable def c1831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3c30f030f0c3cc3fc3e000ccf23ccbf32f3cb003
noncomputable def c1831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1831tl c1831tr
noncomputable def c1831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1831t⟩
theorem c1831tl_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tl.values = true := by
  decide +kernel
theorem c1831tr_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831tr.values = true := by
  decide +kernel
theorem c1831t_closed : every (GhostNGram.checkLocal c1831M c1831S 1) c1831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1831tl c1831tr (by decide +kernel) c1831tl_closed c1831tr_closed
noncomputable def c1831 : VerifiedNonhalting4 := ⟨c1831M,
  GhostNGram.check_neverHalts c1831M c1831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1831t_closed)⟩
noncomputable def c1832M : Machine 4 := unpackMachine4 5349355217
noncomputable def c1832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2fcc80f2cccbccd0cc8f32c3370c10337c3000c0c300304ccd
noncomputable def c1832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3c0c3c30f30f3c0c303cc0cc3ef3c803ef0fbf03
noncomputable def c1832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1832tl c1832tr
noncomputable def c1832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1832t⟩
theorem c1832tl_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tl.values = true := by
  decide +kernel
theorem c1832tr_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832tr.values = true := by
  decide +kernel
theorem c1832t_closed : every (GhostNGram.checkLocal c1832M c1832S 1) c1832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1832tl c1832tr (by decide +kernel) c1832tl_closed c1832tr_closed
noncomputable def c1832 : VerifiedNonhalting4 := ⟨c1832M,
  GhostNGram.check_neverHalts c1832M c1832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1832t_closed)⟩
noncomputable def c1833M : Machine 4 := unpackMachine4 5413355217
noncomputable def c1833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c304ccd00c3c300307ccd
noncomputable def c1833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f030f0c3f3cbc3e000c00f
noncomputable def c1833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1833tl c1833tr
noncomputable def c1833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1833t⟩
theorem c1833tl_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tl.values = true := by
  decide +kernel
theorem c1833tr_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833tr.values = true := by
  decide +kernel
theorem c1833t_closed : every (GhostNGram.checkLocal c1833M c1833S 1) c1833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1833tl c1833tr (by decide +kernel) c1833tl_closed c1833tr_closed
noncomputable def c1833 : VerifiedNonhalting4 := ⟨c1833M,
  GhostNGram.check_neverHalts c1833M c1833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1833t_closed)⟩
noncomputable def c1834M : Machine 4 := unpackMachine4 5541355217
noncomputable def c1834tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f334f0cd03337fff0ff3c3f3f000307ff30fccc03f30ff0c00030fc0c00c300ccc3f0f0
noncomputable def c1834tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f33f0c330f3330c03033030cc3c33ccf8f03e3f0f830f23ff3403320f3c8ff3e
noncomputable def c1834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62413) c1834tl c1834tr
noncomputable def c1834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1834t⟩
theorem c1834tl_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tl.values = true := by
  decide +kernel
theorem c1834tr_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834tr.values = true := by
  decide +kernel
theorem c1834t_closed : every (GhostNGram.checkLocal c1834M c1834S 2) c1834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62413) c1834tl c1834tr (by decide +kernel) c1834tl_closed c1834tr_closed
noncomputable def c1834 : VerifiedNonhalting4 := ⟨c1834M,
  GhostNGram.check_neverHalts c1834M c1834S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1834t_closed)⟩
noncomputable def c1835M : Machine 4 := unpackMachine4 5605355217
noncomputable def c1835tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x3bebbdc9be0efa8f726f83beaddc9be000a80726f8ec56ddef723b15ef7bdc8002b26c9be3b15c9bbdc8ec57b937723b15807bdc8ec56393772000000001803bd60000603b158003dc8ec56d937723b158f7bdc8
noncomputable def c1835tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xefeef72f593bfa3dcbd64efeb772f59000e01cbd64000364dc5501dfb937154003c9b2f597f63bdef0b5fd88f7bc2d7f62ddef0b5fd8807bc2d0000dc208040778003c2d7f6326ef0b40000e4dc55
noncomputable def c1835tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c1835tll c1835tlr
noncomputable def c1835trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xefeee4d8e23bfa3936388efeb64d8e27f62ddc96d9fd8c9b25b67f623dc96d9fd8ef725b601df26e3a880000e5ea9e0000d97aa78003800379200018410e08077800058e000edc21e49fd880725b6
noncomputable def c1835trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1fdb6f7b9637f6c3dee58dfdb377b9637f6c01ee58c07b364d96301edb93658dfdb49bb96301ec000e58cefeb778b473bfbbde2d1c003c9b8b3f000126e100c0038078b3f3bfa3de2d1c07b0e4d963
noncomputable def c1835tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32193768182) c1835trl c1835trr
noncomputable def c1835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c1835tl c1835tr
noncomputable def c1835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x6f7b6ef63dee4dd807b9371bdc9bb90f72936401cb726b64d1c9adc200018000), (unpackWindows 5 3 5 0x1dfd7f6203bc0038000), c1835t⟩
theorem c1835tll_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tll.values = true := by
  decide +kernel
theorem c1835tlr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tlr.values = true := by
  decide +kernel
theorem c1835tl_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c1835tll c1835tlr (by decide +kernel) c1835tll_closed c1835tlr_closed
theorem c1835trl_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835trl.values = true := by
  decide +kernel
theorem c1835trr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835trr.values = true := by
  decide +kernel
theorem c1835tr_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32193768182) c1835trl c1835trr (by decide +kernel) c1835trl_closed c1835trr_closed
theorem c1835t_closed : every (GhostNGram.checkLocal c1835M c1835S 2) c1835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c1835tl c1835tr (by decide +kernel) c1835tl_closed c1835tr_closed
noncomputable def c1835 : VerifiedNonhalting4 := ⟨c1835M,
  GhostNGram.check_neverHalts c1835M c1835S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1835t_closed)⟩
noncomputable def c1836M : Machine 4 := unpackMachine4 5669355217
noncomputable def c1836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3c0c3f3cbc3ec30ff320cc8f323334030f0c00c1f334cf2
noncomputable def c1836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1836t⟩
theorem c1836t_closed : every (GhostNGram.checkLocal c1836M c1836S 1) c1836t.values = true := by
  decide +kernel
noncomputable def c1836 : VerifiedNonhalting4 := ⟨c1836M,
  GhostNGram.check_neverHalts c1836M c1836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1836t_closed)⟩
noncomputable def c1837M : Machine 4 := unpackMachine4 5733355217
noncomputable def c1837tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c1837tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c803320c3c8f3cd00304f0cd3f334ffcd
noncomputable def c1837tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c1837tll c1837tlr
noncomputable def c1837tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c0c0f0cc3cc3c33030cccc333f0c0f0300c0c33030000cfc3e3ccf8ff3e0300c3f03
noncomputable def c1837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c1837tl c1837tr
noncomputable def c1837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c1837t⟩
theorem c1837tll_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tll.values = true := by
  decide +kernel
theorem c1837tlr_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tlr.values = true := by
  decide +kernel
theorem c1837tl_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c1837tll c1837tlr (by decide +kernel) c1837tll_closed c1837tlr_closed
theorem c1837tr_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837tr.values = true := by
  decide +kernel
theorem c1837t_closed : every (GhostNGram.checkLocal c1837M c1837S 2) c1837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c1837tl c1837tr (by decide +kernel) c1837tl_closed c1837tr_closed
noncomputable def c1837 : VerifiedNonhalting4 := ⟨c1837M,
  GhostNGram.check_neverHalts c1837M c1837S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1837t_closed)⟩
noncomputable def c1838M : Machine 4 := unpackMachine4 5925355217
noncomputable def c1838tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff00cfc333f03cfc030f0000c03030fc0c330f0
noncomputable def c1838tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3c1cc30433c1ccf0700c13ffc030010030430c1
noncomputable def c1838tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c1838tlll c1838tllr
noncomputable def c1838tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cdc033430cd3c337300dcff04ffc10c03400cd
noncomputable def c1838tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303320ff373fcd00ccb0fcd30f3433cd03f34cfcd
noncomputable def c1838tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197581) c1838tlrl c1838tlrr
noncomputable def c1838tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c1838tll c1838tlr
noncomputable def c1838trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3e00cfb033e30cfb003e0c3cb30f2000f8f03e
noncomputable def c1838trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3300ccf033330ccc003333cf83f3ecfcfb0033
noncomputable def c1838trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200510) c1838trll c1838trlr
noncomputable def c1838trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff300fcf03f303fcc00f333ccc3f33cfcccc0f3
noncomputable def c1838trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf0fccc3c0f0fc3c3f030fc003cc00f00c3c330f
noncomputable def c1838trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15) c1838trrl c1838trrr
noncomputable def c1838tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200499) c1838trl c1838trr
noncomputable def c1838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1838tl c1838tr
noncomputable def c1838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c1838t⟩
theorem c1838tlll_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tlll.values = true := by
  decide +kernel
theorem c1838tllr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tllr.values = true := by
  decide +kernel
theorem c1838tll_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c1838tlll c1838tllr (by decide +kernel) c1838tlll_closed c1838tllr_closed
theorem c1838tlrl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tlrl.values = true := by
  decide +kernel
theorem c1838tlrr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tlrr.values = true := by
  decide +kernel
theorem c1838tlr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197581) c1838tlrl c1838tlrr (by decide +kernel) c1838tlrl_closed c1838tlrr_closed
theorem c1838tl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c1838tll c1838tlr (by decide +kernel) c1838tll_closed c1838tlr_closed
theorem c1838trll_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trll.values = true := by
  decide +kernel
theorem c1838trlr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trlr.values = true := by
  decide +kernel
theorem c1838trl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200510) c1838trll c1838trlr (by decide +kernel) c1838trll_closed c1838trlr_closed
theorem c1838trrl_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trrl.values = true := by
  decide +kernel
theorem c1838trrr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trrr.values = true := by
  decide +kernel
theorem c1838trr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15) c1838trrl c1838trrr (by decide +kernel) c1838trrl_closed c1838trrr_closed
theorem c1838tr_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200499) c1838trl c1838trr (by decide +kernel) c1838trl_closed c1838trr_closed
theorem c1838t_closed : every (GhostNGram.checkLocal c1838M c1838S 2) c1838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1838tl c1838tr (by decide +kernel) c1838tl_closed c1838tr_closed
noncomputable def c1838 : VerifiedNonhalting4 := ⟨c1838M,
  GhostNGram.check_neverHalts c1838M c1838S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1838t_closed)⟩
noncomputable def c1839M : Machine 4 := unpackMachine4 5989355217
noncomputable def c1839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f32c304ccd00c3c300307ccd
noncomputable def c1839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c0f3f3c8c3ef0fb0f3
noncomputable def c1839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1839tl c1839tr
noncomputable def c1839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1839t⟩
theorem c1839tl_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tl.values = true := by
  decide +kernel
theorem c1839tr_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839tr.values = true := by
  decide +kernel
theorem c1839t_closed : every (GhostNGram.checkLocal c1839M c1839S 1) c1839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1839tl c1839tr (by decide +kernel) c1839tl_closed c1839tr_closed
noncomputable def c1839 : VerifiedNonhalting4 := ⟨c1839M,
  GhostNGram.check_neverHalts c1839M c1839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1839t_closed)⟩
noncomputable def c1840M : Machine 4 := unpackMachine4 6053355217
noncomputable def c1840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8332ccc8f32c304ccd00c3c300307ccd
noncomputable def c1840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0f0c3f30ff0cc0f3f0fb03330cf0f3
noncomputable def c1840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1840tl c1840tr
noncomputable def c1840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1840t⟩
theorem c1840tl_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tl.values = true := by
  decide +kernel
theorem c1840tr_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840tr.values = true := by
  decide +kernel
theorem c1840t_closed : every (GhostNGram.checkLocal c1840M c1840S 1) c1840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1840tl c1840tr (by decide +kernel) c1840tl_closed c1840tr_closed
noncomputable def c1840 : VerifiedNonhalting4 := ⟨c1840M,
  GhostNGram.check_neverHalts c1840M c1840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1840t_closed)⟩
noncomputable def c1841M : Machine 4 := unpackMachine4 6245355217
noncomputable def c1841tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcd3ff343fc10330433c13c3343ff0fffc033f0000c3f030fcfc000c1
noncomputable def c1841tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f333ccc3f333fccff3e03cccf03e0c3c83cf203cf8c0f3
noncomputable def c1841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c1841tl c1841tr
noncomputable def c1841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c1841t⟩
theorem c1841tl_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tl.values = true := by
  decide +kernel
theorem c1841tr_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841tr.values = true := by
  decide +kernel
theorem c1841t_closed : every (GhostNGram.checkLocal c1841M c1841S 2) c1841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c1841tl c1841tr (by decide +kernel) c1841tl_closed c1841tr_closed
noncomputable def c1841 : VerifiedNonhalting4 := ⟨c1841M,
  GhostNGram.check_neverHalts c1841M c1841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1841t_closed)⟩
noncomputable def c1842M : Machine 4 := unpackMachine4 6373355217
noncomputable def c1842tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf30c3c8f03e000ccf0cd000c3f030003040332
noncomputable def c1842tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c00cf00f3c000f00fcc33f303fcc330f
noncomputable def c1842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c1842tl c1842tr
noncomputable def c1842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1842t⟩
theorem c1842tl_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tl.values = true := by
  decide +kernel
theorem c1842tr_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842tr.values = true := by
  decide +kernel
theorem c1842t_closed : every (GhostNGram.checkLocal c1842M c1842S 2) c1842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c1842tl c1842tr (by decide +kernel) c1842tl_closed c1842tr_closed
noncomputable def c1842 : VerifiedNonhalting4 := ⟨c1842M,
  GhostNGram.check_neverHalts c1842M c1842S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1842t_closed)⟩
noncomputable def c1843M : Machine 4 := unpackMachine4 7717355237
noncomputable def c1843tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc103307f3f0fffc00c0c03cc3f0f0000c3f03000cc3fcf0
noncomputable def c1843tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cf33e3fcf8330f0c3c83cf23cf34ffcd00cc8f03e
noncomputable def c1843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c1843tl c1843tr
noncomputable def c1843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1843t⟩
theorem c1843tl_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tl.values = true := by
  decide +kernel
theorem c1843tr_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843tr.values = true := by
  decide +kernel
theorem c1843t_closed : every (GhostNGram.checkLocal c1843M c1843S 2) c1843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c1843tl c1843tr (by decide +kernel) c1843tl_closed c1843tr_closed
noncomputable def c1843 : VerifiedNonhalting4 := ⟨c1843M,
  GhostNGram.check_neverHalts c1843M c1843S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1843t_closed)⟩
noncomputable def c1844M : Machine 4 := unpackMachine4 7717355257
noncomputable def c1844tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30c83c323c337c30100307f0cd00c04fc0cff0300c0c000c3f0300f030c301
noncomputable def c1844tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3ff03efc3c8f03e0cc3ff3320c3c83332ff0c803323ccc8f0f2
noncomputable def c1844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c1844tl c1844tr
noncomputable def c1844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c1844t⟩
theorem c1844tl_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tl.values = true := by
  decide +kernel
theorem c1844tr_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844tr.values = true := by
  decide +kernel
theorem c1844t_closed : every (GhostNGram.checkLocal c1844M c1844S 2) c1844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c1844tl c1844tr (by decide +kernel) c1844tl_closed c1844tr_closed
noncomputable def c1844 : VerifiedNonhalting4 := ⟨c1844M,
  GhostNGram.check_neverHalts c1844M c1844S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1844t_closed)⟩
noncomputable def c1845M : Machine 4 := unpackMachine4 7717355277
noncomputable def c1845t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330f00cc830f23c0f800c1000c3f03003030f0cd
noncomputable def c1845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c1845t⟩
theorem c1845t_closed : every (GhostNGram.checkLocal c1845M c1845S 2) c1845t.values = true := by
  decide +kernel
noncomputable def c1845 : VerifiedNonhalting4 := ⟨c1845M,
  GhostNGram.check_neverHalts c1845M c1845S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1845t_closed)⟩
noncomputable def c1846M : Machine 4 := unpackMachine4 7717355337
noncomputable def c1846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fcc0307f0cf030f0cf333ff00033f3000c3c30f3c0c0c
noncomputable def c1846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fffefcfbcfe0c3ccf23fcbfcdf334fcd0ccbc3e
noncomputable def c1846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c1846tl c1846tr
noncomputable def c1846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1846t⟩
theorem c1846tl_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tl.values = true := by
  decide +kernel
theorem c1846tr_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846tr.values = true := by
  decide +kernel
theorem c1846t_closed : every (GhostNGram.checkLocal c1846M c1846S 1) c1846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c1846tl c1846tr (by decide +kernel) c1846tl_closed c1846tr_closed
noncomputable def c1846 : VerifiedNonhalting4 := ⟨c1846M,
  GhostNGram.check_neverHalts c1846M c1846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1846t_closed)⟩
noncomputable def c1847M : Machine 4 := unpackMachine4 7717355357
noncomputable def c1847tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x320100012a408072f5c2548643b563b521932f58ed4864000109520700000ed481c00000000600ed48000180cbd20000600ed5c254864
noncomputable def c1847tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5e5e0001238000006438200014810e08076800048e5e5f2a424b4076da9092d01da000ec957978003b2501db2a424b5797da9092d
noncomputable def c1847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94962177) c1847tll c1847tlr
noncomputable def c1847trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ebcda907ca3b57484b349abcca907ca7af32a41f29abcda907ca5e5f09517080768ed45c2000f2a41a48003da9069201db09517097978ed45c2
noncomputable def c1847trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7af201da8fdabcd212a3f7af3484a8fdabc8076a3f7af2000df68003d212a373b5601db34b2f58076cd26af2000df680038076a37
noncomputable def c1847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3501960801490) c1847trl c1847trr
noncomputable def c1847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939538066) c1847tl c1847tr
noncomputable def c1847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xec3b5212a5212b5212a400018000), (unpackWindows 8 3 5 0x7af2d5e579780edcbd676ac0038000), c1847t⟩
theorem c1847tll_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tll.values = true := by
  decide +kernel
theorem c1847tlr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tlr.values = true := by
  decide +kernel
theorem c1847tl_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94962177) c1847tll c1847tlr (by decide +kernel) c1847tll_closed c1847tlr_closed
theorem c1847trl_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847trl.values = true := by
  decide +kernel
theorem c1847trr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847trr.values = true := by
  decide +kernel
theorem c1847tr_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3501960801490) c1847trl c1847trr (by decide +kernel) c1847trl_closed c1847trr_closed
theorem c1847t_closed : every (GhostNGram.checkLocal c1847M c1847S 2) c1847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939538066) c1847tl c1847tr (by decide +kernel) c1847tl_closed c1847tr_closed
noncomputable def c1847 : VerifiedNonhalting4 := ⟨c1847M,
  GhostNGram.check_neverHalts c1847M c1847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1847t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
