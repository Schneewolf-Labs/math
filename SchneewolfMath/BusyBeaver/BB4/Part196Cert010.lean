import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c798M : Machine 4 := unpackMachine4 3307903217
noncomputable def c798tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2e3d530d4ffb8f54c3500018c528740005294a1d00018a52876ed98003d2501dc0001434000629428100014c60a04000000328100000000601b34800018000014a50a07ff7000050d
noncomputable def c798tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7763148d13fdd8c52344ff762948d1ffdd4a5234407762948d1ffdd8a52347f76807aa4d01dd4a52347fff800aeb9000e002bae4fff800aeb905da01ea934ff752948d1
noncomputable def c798tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4396854627381) c798tlll c798tllr
noncomputable def c798tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3ff700038e9000f4a529f40776a988e13fdc3d52387ff70f548e1ffddaa6238407fea98c5d3fffaa63177ff7007a8d13fdd4c62347ff753188d10001aa63177fffea98c5d
noncomputable def c798tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7fd318a7d3fff4c629f7fffe314a7d01ff8c529f4fffe314a7d000f4c629f4fffe294a7dffff8a529f4003e294a7d3fff4a529f7fffd294a7d01ff8a529f4003e314a7d
noncomputable def c798tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34312112765) c798tlrl c798tlrr
noncomputable def c798tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4395734485201) c798tll c798tlr
noncomputable def c798trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3fffd291fba000f8a47ee807fd291fbafffe01c7ee8003d291fba3fff4a47ee817680009aafdda00026a8000630538200000194e08000528538200000576e78fff8071fba
noncomputable def c798trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfff8f51fbafffe3d47ee8fffe311fbaffff4c47ee807fe311fbaffff8c47eebfffea91fba000f4c47ee807fea91fba3fff8a47eebfffe291fba3fffaa47ee8fffd311fba
noncomputable def c798trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 34328879034) c798trll c798trlr
noncomputable def c798trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7fd2947473fff4a51d1c003d318717000f4a51c5c003e294717fffe000dd1ffff815dbfebb66000120c07f815dbfe3fee0029bdbffb800a6f63ffe0576ff80038003717
noncomputable def c798trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3fffd318747fffe01e9d1ffffea98747fffe3d51d1c07fea987473fff4c61d1cfffe314747ffff8c51d1ffffe29474701ff8a51d1cfffe29474701ff8c51d1cfff8f54747
noncomputable def c798trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4397998884679) c798trrl c798trrr
noncomputable def c798tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3087050486) c798trl c798trr
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4397999426173) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3d5318d5303d5318a6294a52800280018000), (unpackWindows 11 3 5 0x1fffcfff80ffffee7fdc00bddb3fdda0bb40038000), c798t⟩
theorem c798tlll_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tlll.values = true := by
  decide +kernel
theorem c798tllr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tllr.values = true := by
  decide +kernel
theorem c798tll_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4396854627381) c798tlll c798tllr (by decide +kernel) c798tlll_closed c798tllr_closed
theorem c798tlrl_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tlrl.values = true := by
  decide +kernel
theorem c798tlrr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tlrr.values = true := by
  decide +kernel
theorem c798tlr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34312112765) c798tlrl c798tlrr (by decide +kernel) c798tlrl_closed c798tlrr_closed
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4395734485201) c798tll c798tlr (by decide +kernel) c798tll_closed c798tlr_closed
theorem c798trll_closed : every (GhostNGram.checkLocal c798M c798S 2) c798trll.values = true := by
  decide +kernel
theorem c798trlr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798trlr.values = true := by
  decide +kernel
theorem c798trl_closed : every (GhostNGram.checkLocal c798M c798S 2) c798trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 34328879034) c798trll c798trlr (by decide +kernel) c798trll_closed c798trlr_closed
theorem c798trrl_closed : every (GhostNGram.checkLocal c798M c798S 2) c798trrl.values = true := by
  decide +kernel
theorem c798trrr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798trrr.values = true := by
  decide +kernel
theorem c798trr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4397998884679) c798trrl c798trrr (by decide +kernel) c798trrl_closed c798trrr_closed
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 2) c798tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3087050486) c798trl c798trr (by decide +kernel) c798trl_closed c798trr_closed
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 2) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4397999426173) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 2613503217
noncomputable def c799t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fcb0cdcf340fec0340f10fc4c3100c03f03cc730d
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c799t⟩
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  decide +kernel
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 3007103217
noncomputable def c800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf03fb3cd0fc83c3cc340f1c034c3100c03303cc70cd
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  decide +kernel
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 3647103217
noncomputable def c801t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf0fcb0cdcf340fec0340f10fc4c3100c03f03cc730d
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  decide +kernel
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 2635911217
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcb3f200c8c32f0c8cf1f3c40f100c3030c3c700d
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfff38c03f00c3cecf380ceffc800ec338fce
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 2639111217
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c320fcb032c03403230c8cf1f3c40f100c3030c3c400d
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff00c0cfc33cfceff383ce3fcbff2cf38c03
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 2664711217
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c034ccdf334cf100c303003c7cf1
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf3ffbffef00ff3e0fc833e3cf83fe
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 2667911217
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb00d30c8cf100c303003c7cf1
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fffef00c3fef0f8cfef3f8ffe
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 2671111217
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff00cccf3ff83f20ffbffe30cbcf1c0340f100c303033c7c32
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 2754311217
noncomputable def c807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff00cccfffcb3f23fc8c03f0cb03230cb0f100c00f1c0343f2
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c807t⟩
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  decide +kernel
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 2946311297
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd03c700dcc34c0c00c0c300cc030c
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffc0c0c3330fc030cc83f2c00f303
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 2946311337
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf30c83f2f00c0f100c000c303300d
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 2946311357
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x320c0c800f100034c00d000c4c031000c0000c0c033c031
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c300f3c03ff00f00fc830030c3c8f0f2fc3c8f003
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 2) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 2946311397
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c700d30c803100c0c0cf033031
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0ff03fc0333cbcf20fc800f
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 2946311537
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3343f1c03730d3cf00fc00c03f030f00f1
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff30ffc3333fc0330c8f320fcbf03
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 2946311557
noncomputable def c813t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330cccff00c3320fcbf03033700dcc3433c00c0c3c03c4c32
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c813t⟩
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  decide +kernel
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 2946311597
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330d003700d0c34c3c00c033000f00f1
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccffc0c0c3033fc0330c83f2300cf03
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 3013511217
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc800ef00cc0d00c00f1c034c32
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 3029511217
noncomputable def c816t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc800ef00cc0d00c00f1c034c32
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c816t⟩
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  decide +kernel
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 3061511217
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3730d3c370cd0fc700d00c00f003c4c0d
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff30ffc3333fc033cc83f200fbf03
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 3272711217
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30cb0f100c3c3003c700d
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333cf0e3fcbff20c3bf0e
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 3275911217
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233cbc32f334c3203cb0f1c03703100c3c3003c4ccd
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0ffc3bc33f03c30ecc38ff20fcb3f2ffc8f0e
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 3288711217
noncomputable def c820tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xd525491d0000000f5491d00000d5f5428100000000032810000095f54281000ea0000040d000f16ea92bd0000f10007abd0ef7b11b7546c8000000000018001fb100000180ef7b1a37546c8ef7b1000036e8
noncomputable def c820tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xfda3754975000000006538201faa00f577e93f7aa0007a45d01faad52577e9000fd1b754975000eaa4afacd1000ea1eafacd100007d5257d453f7bd0006dd453f7bd6ea8dd450000700f57d453f7aa6ea9245d
noncomputable def c820tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1086626741573) c820tll c820tlr
noncomputable def c820trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0x76ea92a76000070007aa760000795f59eaa000fda4aefeaa000fd1eaefeaa00007d5f59eaa0000700008eaa01fbdd5248eaa00000a4afaa1e00000a4a92382000001ea92382000001eafaa1e01fbd00f48eaa
noncomputable def c820trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 13 0xfda4afa567000fd1eafa56700007d52548cb01fbdd525753f01fbd00f5753f0000700f548cb000fd000008a33f7bd6ea928a30000795f5451701fbdd51baa76000070000351700007d5f545173f7bd0007a8a3
noncomputable def c820tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 34896623676022) c820trl c820trr
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 3198702466) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 4 5 0x1eafaa4afad51ba00dba0007a00f57d5257d5f5495f54a37541b75400f54d52546ea926ea8d0006d0000300000), (unpackWindows 5 4 5 0x3f7bd01fbd000fd0000700000), c820t⟩
theorem c820tll_closed : every (GhostNGram.checkLocal c820M c820S 3) c820tll.values = true := by
  decide +kernel
theorem c820tlr_closed : every (GhostNGram.checkLocal c820M c820S 3) c820tlr.values = true := by
  decide +kernel
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 3) c820tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1086626741573) c820tll c820tlr (by decide +kernel) c820tll_closed c820tlr_closed
theorem c820trl_closed : every (GhostNGram.checkLocal c820M c820S 3) c820trl.values = true := by
  decide +kernel
theorem c820trr_closed : every (GhostNGram.checkLocal c820M c820S 3) c820trr.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 3) c820tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 34896623676022) c820trl c820trr (by decide +kernel) c820trl_closed c820trr_closed
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 3) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 3198702466) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 3291911217
noncomputable def c821tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c0fcf03fcc3ff303c3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c821tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3343ccd30c34cf0d0c33400f130034fff03cfc3f3f0fffc0cc0d
noncomputable def c821tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c821tll c821tlr
noncomputable def c821trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc38330e0f0c803f20303800320c0c83fcd0cf34f3cd3ff340c32
noncomputable def c821trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cf3330fcccff330f0ccfc330fc3830333c0cc3333
noncomputable def c821tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3854) c821trl c821trr
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c821t⟩
theorem c821tll_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tll.values = true := by
  decide +kernel
theorem c821tlr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tlr.values = true := by
  decide +kernel
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c821tll c821tlr (by decide +kernel) c821tll_closed c821tlr_closed
theorem c821trl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821trl.values = true := by
  decide +kernel
theorem c821trr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821trr.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3854) c821trl c821trr (by decide +kernel) c821trl_closed c821trr_closed
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 2) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 3295111217
noncomputable def c822tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00d003c4c0f1f03c4c331000c3f03000cc7c331
noncomputable def c822tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf2033c83cf23f3c8f0323c337f0cd0c0cbf032
noncomputable def c822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c822tll c822tlr
noncomputable def c822trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ffcc38f033fc0cc330e0cfc8f3f2fcfc8f30e
noncomputable def c822trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33c30cf3c33cf30f3f03ffc0f0cc3ff30f
noncomputable def c822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15375) c822trl c822trr
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c822t⟩
theorem c822tll_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tll.values = true := by
  decide +kernel
theorem c822tlr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tlr.values = true := by
  decide +kernel
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c822tll c822tlr (by decide +kernel) c822tll_closed c822tlr_closed
theorem c822trl_closed : every (GhostNGram.checkLocal c822M c822S 2) c822trl.values = true := by
  decide +kernel
theorem c822trr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822trr.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15375) c822trl c822trr (by decide +kernel) c822trl_closed c822trr_closed
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 2) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 3304711217
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c034ccdf334cf100c3c3003c7cf1
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf3ffbffef0cff3e0fc833e3cf83fe
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 1) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 3307911217
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c323337ccd30c80f100c3c30c0c700d
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333fc33f03cf3ef3c83f20cfbf3e
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 3323911217
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c334f3cd30034c30d33c37f3f0fffc3f0f0000c3f030ff3c000f1
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cf0f33cf0333ccccff330ccf83f3e0c0c83c3200fc80cfe
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 2) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 3394311217
noncomputable def c826t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2f0ccc3200c00f1c037c32
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c826t⟩
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 1) c826t.values = true := by
  decide +kernel
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 3586311237
noncomputable def c827t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333cff20fcb3f2ffc8c32c3c700df330030c030ccc03c7c32
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c827t⟩
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  decide +kernel
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 3586311337
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33333cc320fcbc3303c700d00c030c333330d
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 3586311397
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fcbc330c3f00d00c0ccc03c4c32
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 3586311537
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd03c43f1c0343fc00c03f033f0ffc
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3fff3333fc3330c8f320fcbcf3
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 3586311557
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3700dc3343cd3ff00f100c0cfc0ff03f1
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cff3ffccccff0cccf30cc8f320fcbcf3
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 3586311597
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf373cdc0340cdc334ffc03c4cfc00c03f00ff03f1
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3fcfff3333ccf3f3cc3f20cc8f32f0cc3f3
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 3653511217
noncomputable def c833tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cdc0370cd33340f100c00f00fc03f1
noncomputable def c833tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333c30e30c8f320fcbc33
noncomputable def c833t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c833tl c833tr
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c833t⟩
theorem c833tl_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tl.values = true := by
  decide +kernel
theorem c833tr_closed : every (GhostNGram.checkLocal c833M c833S 1) c833tr.values = true := by
  decide +kernel
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c833tl c833tr (by decide +kernel) c833tl_closed c833tr_closed
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 3669511217
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f33333c3f20c3bc33cc34ccd00c00f1c034c32
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 3701511217
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f370cd33373cd0fc700d00c00f003c730d
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcff3cfff3333fc333cc83f20cfbf33
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 2635919217
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cccf00380ce0f3b00d00c80f100c303033c43f2
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 2645519217
noncomputable def c837tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1cfc00f133c733000c30300cc30f0
noncomputable def c837tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf300cf03333c3f2cc370cdcf343ce
noncomputable def c837t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c837tl c837tr
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837tl_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tl.values = true := by
  decide +kernel
theorem c837tr_closed : every (GhostNGram.checkLocal c837M c837S 1) c837tr.values = true := by
  decide +kernel
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c837tl c837tr (by decide +kernel) c837tl_closed c837tr_closed
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 2667919217
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcb00df0c8cf100c303003c7cf1
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc03f00cffe33fbcfe0ffbffe
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 2677519217
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff103c4cf10fc43f000c3030c3c33f0
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf03333c3fec3373cd0fc8c03
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 1) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 2754319217
noncomputable def c840t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc033fcbff2f00f0320fcb0f100c00f1c0373f2
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c840t⟩
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  decide +kernel
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 2946319237
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8c0303c4030003300d
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 2946319257
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03703103c7c0c00c000c3030031
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc0ff03cc0333cbcf20fcbc03
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 2946319277
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2300f00d00c000c03c4032
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 2946319297
noncomputable def c844t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c003300f00d00c000c03c43f2
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c844t⟩
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  decide +kernel
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 2946319337
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8c0303c4030003300d
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 2946319357
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df0340f1003700df03003100c000c3033031
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c00f303fc0f000cc0333cbcf20fcbc03
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 2946319377
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2300f00d00c000c03c4032
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 2946319397
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c003300f00d00c000c03c43f2
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 2946319437
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cccf03343f2300c0f1c034f3000c0c3000f330d
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 2946319477
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cccff0c83f2300c0f1c034c3c00c003cf0f0c32
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 2946319497
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8c0303c403000f300d
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 2946319537
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf300f3cd0fc8f03cc343f1c03403c00c00f003c70cd
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 2946319557
noncomputable def c853t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8c0303c403000f300d
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  decide +kernel
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 2946319577
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33cf00ffc03c3003fc3c803f20c03c30f23003400f2f00c40030000f0c031003c4f0f2
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 2) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 2946319597
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f2300c0c303c700d00c033000f330d
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 3010319217
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c034c0df0340f100c0031c0c400d
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf003cc0ff03cc03f3c83f2000fc03
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 1) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 3077519217
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0038c03c03403003c43f2
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 3093519217
noncomputable def c858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0038c03c03403003c43f2
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c858t⟩
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  decide +kernel
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 3125519217
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf300c3f200f8f03c33700dcc340f100c00f00fc73cd
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 3394319217
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333cc33f0cfc3200c00f1c0343f2
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 3586319237
noncomputable def c861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f230cc0f100c000c033300d
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c861t⟩
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  decide +kernel
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 3586319257
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3400dc0340f100c00f003303f1
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cf33333c033c3373cd0fc8c33
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 3586319297
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233cb00d03c70f103cbccc00c70cc00c00cc3333031
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc03cc0ff03cc33f0ccff20fcb3f2ffc800f
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 3586319337
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfcc343f230cc0f100c0330033300d
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 3586319357
noncomputable def c865tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c70310cc73313333ccc00c00f00330031
noncomputable def c865tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cd3c37f0dc33430d0fc73f1c03730d
noncomputable def c865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c865tll c865tlr
noncomputable def c865trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3300ccc33f0ccff233cbcf20fcbff2
noncomputable def c865trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f003cc0ff03ff0f
noncomputable def c865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c865trl c865trr
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c865t⟩
theorem c865tll_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tll.values = true := by
  decide +kernel
theorem c865tlr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tlr.values = true := by
  decide +kernel
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c865tll c865tlr (by decide +kernel) c865tll_closed c865tlr_closed
theorem c865trl_closed : every (GhostNGram.checkLocal c865M c865S 1) c865trl.values = true := by
  decide +kernel
theorem c865trr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865trr.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 1) c865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c865trl c865trr (by decide +kernel) c865trl_closed c865trr_closed
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 3586319377
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333cf330fc8c3333cf3cdcc370cd03c403003303ccc034332
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 3586319397
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3cccccf30cf3cd0fc8333cc343f1c0340cc00c00f003c70cd
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 3586319437
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f333cccd0fc8c3303f00f100c3c3030f300d
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 3586319457
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0340f1c034c0df3f003100c00fc33f3031
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf003cc0ff03cc3333cbcf20fcbc33
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 3586319497
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf303fc0f30cfcf20fcbc33c03703103c4cfc00c00fcf3f0cf2
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 3586319537
noncomputable def c871t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf30cf3cd0fc8f33cc343f1c0340fc00c03f003c70cd
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c871t⟩
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  decide +kernel
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 3586319557
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3cc33cf343f23ccf00dcc340f100c00fc0fc70cd
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 3586319577
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8c3303c403003f300d
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 3586319597
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fccccf30cf3cd0fc8f33cc343f1c0340fc00c03f003c70cd
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 3650319217
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc8c330ccf30d00c00f1c0340cd
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 3733519217
noncomputable def c876t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc80ce30cf00d00c033003c730d
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c876t⟩
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  decide +kernel
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 3765519217
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf30cc3f203f8f33c33700dcc340f100c03f00fc73cd
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 2690335277
noncomputable def c878tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb03d03f70fdc0c40f100c0c3030330f1
noncomputable def c878tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300fc0f333cff2f3c83f2cfcbff2
noncomputable def c878t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c878tl c878tr
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c878t⟩
theorem c878tl_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tl.values = true := by
  decide +kernel
theorem c878tr_closed : every (GhostNGram.checkLocal c878M c878S 1) c878tr.values = true := by
  decide +kernel
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c878tl c878tr (by decide +kernel) c878tl_closed c878tr_closed
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 2754335277
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc03333cff20fcb3f2ffcb0fdc0f40fd03c403030c0c0cc3c7032
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 2818335277
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0f40fdc3f40f100c0c3030330f1
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc03333c003cfc8ff2ffcb003
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 2946335277
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f1c0f700c00c0c300030c0c
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffc8c03333f3f200cb0320fc8ff2
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 1) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 3010335277
noncomputable def c882tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f403dc0f40f100c0c3030330f1
noncomputable def c882tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc03333cff2c0c83f2cfcbff2
noncomputable def c882t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c882tl c882tr
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c882t⟩
theorem c882tl_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tl.values = true := by
  decide +kernel
theorem c882tr_closed : every (GhostNGram.checkLocal c882M c882S 1) c882tr.values = true := by
  decide +kernel
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c882tl c882tr (by decide +kernel) c882tl_closed c882tr_closed
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 3138335277
noncomputable def c883tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3cb0fdc0f40fdc0cb03103c4c0c00c0c3000c70f1
noncomputable def c883tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc03cc0ff03fff2300f3f2f3c83f23fc800f
noncomputable def c883t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c883tl c883tr
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c883t⟩
theorem c883tl_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tl.values = true := by
  decide +kernel
theorem c883tr_closed : every (GhostNGram.checkLocal c883M c883S 1) c883tr.values = true := by
  decide +kernel
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c883tl c883tr (by decide +kernel) c883tl_closed c883tr_closed
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 3266335277
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1c0f40fd3033c0c00c0c30f0c00f1
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffc8c33333f3f2f3f70320fc8ff2
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 3394335277
noncomputable def c885tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0f40fdc3f40f100c0c3030330f1
noncomputable def c885tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fff20fcb3f23fc8c33
noncomputable def c885t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c885tl c885tr
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c885t⟩
theorem c885tl_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tl.values = true := by
  decide +kernel
theorem c885tr_closed : every (GhostNGram.checkLocal c885M c885S 1) c885tr.values = true := by
  decide +kernel
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c885tl c885tr (by decide +kernel) c885tl_closed c885tr_closed
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 3458335277
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f40f100c0c3030330f1
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fff20fcb3f23fc8c33
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 1) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 1) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 3650335277
noncomputable def c887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333cff20fcb3f2ffcb0fdc0f40fd03c403030c0c0cc3c7032
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c887t⟩
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  decide +kernel
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 3778335277
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f40f100c0c3030330f1
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf033f0cf333fff20fcb3f23fc8c33
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 2626335297
noncomputable def c889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc00cccf3fc83f2cfcbff203f70f1c0f4c0c00c0c3003c70fd
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c889t⟩
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  decide +kernel
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 2754335297
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c0f40fdc3f40f100c0c3030330f1
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc03333fff20fcb3f23fcb003
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 1) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 2946335297
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f1c0f4c0c00c0c30f0c3c0c
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcb003333f3f233f7cfd0fc8ff2
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 3394335297
noncomputable def c892tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c0f40fdc3f40f100c0c3030330f1
noncomputable def c892tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fff20fcb3f23fcb033
noncomputable def c892t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c892tl c892tr
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c892t⟩
theorem c892tl_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tl.values = true := by
  decide +kernel
theorem c892tr_closed : every (GhostNGram.checkLocal c892M c892S 1) c892tr.values = true := by
  decide +kernel
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c892tl c892tr (by decide +kernel) c892tl_closed c892tr_closed
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 3586335297
noncomputable def c893tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcff70fd0ff703d03c70f103f40313333cccf3c003030c0cf03033031
noncomputable def c893tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccfc03fff2c0ccc0fcfcbcf20fcb0f2fff40f233c8ff2
noncomputable def c893t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c893tl c893tr
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c893t⟩
theorem c893tl_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tl.values = true := by
  decide +kernel
theorem c893tr_closed : every (GhostNGram.checkLocal c893M c893S 1) c893tr.values = true := by
  decide +kernel
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c893tl c893tr (by decide +kernel) c893tl_closed c893tr_closed
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 2562335337
noncomputable def c894t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f20c33c00fd003c4c03d303f4c00c0c0333030000c0303000033300c
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c894t⟩
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 2) c894t.values = true := by
  decide +kernel
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 2565535377
noncomputable def c895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00e333fff2cfc8ff2003b0fdc0f40fd03c403030c0c0cc3c43f2
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c895t⟩
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  decide +kernel
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 2581535377
noncomputable def c896t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc00e0c33c03f2003f4c0fd0003b300c003c73030000c030300c030c03d
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c896t⟩
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 2) c896t.values = true := by
  decide +kernel
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 2613535377
noncomputable def c897tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c330f0033c33330000c33030cf0c030f0
noncomputable def c897tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43ccccf33030cccc0333c0cccc3330cc
noncomputable def c897tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c897tll c897tlr
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf3c30cf0f33c033e300f8cc3e30cf803f200ff4c3fd303f4c03d330f4c33d333f40ff2
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0x3300), c897t⟩
theorem c897tll_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tll.values = true := by
  decide +kernel
theorem c897tlr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tlr.values = true := by
  decide +kernel
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c897tll c897tlr (by decide +kernel) c897tll_closed c897tlr_closed
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 2) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 2) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 2591135457
noncomputable def c898tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb03d03f70fdf0c40f100c0c3030f30f1
noncomputable def c898tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cf0ffc3cccff33830f3fcbff2333b30f
noncomputable def c898t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c898tl c898tr
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c898t⟩
theorem c898tl_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tl.values = true := by
  decide +kernel
theorem c898tr_closed : every (GhostNGram.checkLocal c898M c898S 1) c898tr.values = true := by
  decide +kernel
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c898tl c898tr (by decide +kernel) c898tl_closed c898tr_closed
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 2623135457
noncomputable def c899tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb03d03f70fdf0c40f100c0c3030f30f1
noncomputable def c899tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcff3f8ccf3fcbff233fbccf
noncomputable def c899t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c899tl c899tr
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c899t⟩
theorem c899tl_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tl.values = true := by
  decide +kernel
theorem c899tr_closed : every (GhostNGram.checkLocal c899M c899S 1) c899tr.values = true := by
  decide +kernel
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c899tl c899tr (by decide +kernel) c899tl_closed c899tr_closed
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 2690335477
noncomputable def c900tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb03d03f70fdc0c40f100c0c3030f30f1
noncomputable def c900tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff00fc0f333cff2f3c83f2cfcbff2
noncomputable def c900t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c900tl c900tr
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c900t⟩
theorem c900tl_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tl.values = true := by
  decide +kernel
theorem c900tr_closed : every (GhostNGram.checkLocal c900M c900S 1) c900tr.values = true := by
  decide +kernel
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c900tl c900tr (by decide +kernel) c900tl_closed c900tr_closed
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 2754335477
noncomputable def c901tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c0f40fdc3f40f100c0c3030f30f1
noncomputable def c901tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333fff20fcb3f23fc8c03
noncomputable def c901t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c901tl c901tr
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c901t⟩
theorem c901tl_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tl.values = true := by
  decide +kernel
theorem c901tr_closed : every (GhostNGram.checkLocal c901M c901S 1) c901tr.values = true := by
  decide +kernel
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c901tl c901tr (by decide +kernel) c901tl_closed c901tr_closed
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 2818335477
noncomputable def c902tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32c0f40fdc3f40f100c0c3030f30f1
noncomputable def c902tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333c003cfc8ff2ffcb003
noncomputable def c902t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c902tl c902tr
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c902t⟩
theorem c902tl_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tl.values = true := by
  decide +kernel
theorem c902tr_closed : every (GhostNGram.checkLocal c902M c902S 1) c902tr.values = true := by
  decide +kernel
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c902tl c902tr (by decide +kernel) c902tl_closed c902tr_closed
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 2946335477
noncomputable def c903tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f70f1c0f7c3c00c0c3030f00f1
noncomputable def c903tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333cff2f0c83f2cfcbff2
noncomputable def c903t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c903tl c903tr
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c903t⟩
theorem c903tl_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tl.values = true := by
  decide +kernel
theorem c903tr_closed : every (GhostNGram.checkLocal c903M c903S 1) c903tr.values = true := by
  decide +kernel
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c903tl c903tr (by decide +kernel) c903tl_closed c903tr_closed
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 3010335477
noncomputable def c904tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f70f1c0f4c3d30f3c3c00c0c30f0c00f1
noncomputable def c904tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff2f00cccf0fcb3f233f7cfdf0c8ff2
noncomputable def c904t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c904tl c904tr
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c904t⟩
theorem c904tl_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tl.values = true := by
  decide +kernel
theorem c904tr_closed : every (GhostNGram.checkLocal c904M c904S 1) c904tr.values = true := by
  decide +kernel
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c904tl c904tr (by decide +kernel) c904tl_closed c904tr_closed
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 3138335477
noncomputable def c905tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb03d03f70fdc0c40f100c0c3030f30f1
noncomputable def c905tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccf3fcbff2f3c83f2cfcbc03
noncomputable def c905t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c905tl c905tr
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c905t⟩
theorem c905tl_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tl.values = true := by
  decide +kernel
theorem c905tr_closed : every (GhostNGram.checkLocal c905M c905S 1) c905tr.values = true := by
  decide +kernel
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c905tl c905tr (by decide +kernel) c905tl_closed c905tr_closed
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 3266335477
noncomputable def c906tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1c0f40fd30f3c3c00c0c30f0c00f1
noncomputable def c906tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcbc33333f3f2f3f7c320fc8ff2
noncomputable def c906t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c906tl c906tr
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c906t⟩
theorem c906tl_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tl.values = true := by
  decide +kernel
theorem c906tr_closed : every (GhostNGram.checkLocal c906M c906S 1) c906tr.values = true := by
  decide +kernel
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c906tl c906tr (by decide +kernel) c906tl_closed c906tr_closed
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 3394335477
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333cff20fcb3f2ffcb0fdc0f40fd03c403030c0c3cc3c7c32
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 3458335477
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333cff20fcb3f2ffcb0fdc0f40fd03c403030c0c3cc3c7c32
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 3650335477
noncomputable def c909tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c703d03f7c3c00c0c3030f00f1
noncomputable def c909tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcbc33333f3f2f3f7c320fc8ff2
noncomputable def c909t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c909tl c909tr
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c909t⟩
theorem c909tl_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tl.values = true := by
  decide +kernel
theorem c909tr_closed : every (GhostNGram.checkLocal c909M c909S 1) c909tr.values = true := by
  decide +kernel
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 1) c909t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c909tl c909tr (by decide +kernel) c909tl_closed c909tr_closed
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 3778335477
noncomputable def c910t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333cff20fcb3f2ffcb0fdc0f40fd03c403030c0c3cc3c7c32
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c910t⟩
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  decide +kernel
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 2754335497
noncomputable def c911tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f40f100c0c3030f30f1
noncomputable def c911tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333fff20fcb3f23fc8c03
noncomputable def c911t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c911tl c911tr
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c911t⟩
theorem c911tl_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tl.values = true := by
  decide +kernel
theorem c911tr_closed : every (GhostNGram.checkLocal c911M c911S 1) c911tr.values = true := by
  decide +kernel
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c911tl c911tr (by decide +kernel) c911tl_closed c911tr_closed
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 3394335497
noncomputable def c912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333cff20fcb3f2ffcb0fdc0f40fd03c403030c0c3cc3c7c32
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c912t⟩
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  decide +kernel
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 2562335537
noncomputable def c913tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffc33ff033fccc3f0c3fcccff03ff0cc0f033f0000c3303003fc0c0fc
noncomputable def c913tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf0ff3c0ff233ff403f20c33cc0fd30ff40ff1cfff000f1300f40ffd
noncomputable def c913t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c913tl c913tr
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c913t⟩
theorem c913tl_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tl.values = true := by
  decide +kernel
theorem c913tr_closed : every (GhostNGram.checkLocal c913M c913S 2) c913tr.values = true := by
  decide +kernel
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 2) c913t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c913tl c913tr (by decide +kernel) c913tl_closed c913tr_closed
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 2635943217
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcbcf1c0f403203c70f100c303030c4cf1
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cfceff38c03c3383ceffc800e033b3ce
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 3275943217
noncomputable def c915tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc83f2f0f4cfdf3f40f1c3c4c3100c3c30f0c703d
noncomputable def c915tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cccef338c33c0380ce3fcbff2003b0ce
noncomputable def c915t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c915tl c915tr
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c915t⟩
theorem c915tl_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tl.values = true := by
  decide +kernel
theorem c915tr_closed : every (GhostNGram.checkLocal c915M c915S 1) c915tr.values = true := by
  decide +kernel
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c915tl c915tr (by decide +kernel) c915tl_closed c915tr_closed
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 2581543277
noncomputable def c916tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccc4f3130c7f0cc0c7c31cc33f300c3333000c03303cc0f0c
noncomputable def c916tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf40fdccf4c3df0f4f3dffc73f13fc4cf103c70f1f3c703d
noncomputable def c916tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c916tll c916tlr
noncomputable def c916trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc80cecfcbcf20fc8ff2c3cbffd03cb3fd33f7cfd3ff4cf2
noncomputable def c916trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cf0ffc3fccf303cfceff383ce333bccecf3bc0f
noncomputable def c916tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c916trl c916trr
noncomputable def c916t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c916tl c916tr
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c916t⟩
theorem c916tll_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tll.values = true := by
  decide +kernel
theorem c916tlr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tlr.values = true := by
  decide +kernel
theorem c916tl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c916tll c916tlr (by decide +kernel) c916tll_closed c916tlr_closed
theorem c916trl_closed : every (GhostNGram.checkLocal c916M c916S 1) c916trl.values = true := by
  decide +kernel
theorem c916trr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916trr.values = true := by
  decide +kernel
theorem c916tr_closed : every (GhostNGram.checkLocal c916M c916S 1) c916tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c916trl c916trr (by decide +kernel) c916trl_closed c916trr_closed
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c916tl c916tr (by decide +kernel) c916tl_closed c916tr_closed
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 2581543477
noncomputable def c917tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c31ccc70313cf3f3c30c7f300cf333000c03303cc333c
noncomputable def c917tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x333d3cf4c3dffc703df0f7cf1cfc70f1fcc40f133c4ff1
noncomputable def c917tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c917tll c917tlr
noncomputable def c917trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f233cbcf2cfcb3fd3ff4cfd03f70fdf3f7ffd
noncomputable def c917trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccff03ff0ff33f3ce3f3bccec338cce0f3bfce
noncomputable def c917tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c917trl c917trr
noncomputable def c917t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c917tl c917tr
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c917t⟩
theorem c917tll_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tll.values = true := by
  decide +kernel
theorem c917tlr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tlr.values = true := by
  decide +kernel
theorem c917tl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c917tll c917tlr (by decide +kernel) c917tll_closed c917tlr_closed
theorem c917trl_closed : every (GhostNGram.checkLocal c917M c917S 1) c917trl.values = true := by
  decide +kernel
theorem c917trr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917trr.values = true := by
  decide +kernel
theorem c917tr_closed : every (GhostNGram.checkLocal c917M c917S 1) c917tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c917trl c917trr (by decide +kernel) c917trl_closed c917trr_closed
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c917tl c917tr (by decide +kernel) c917tl_closed c917tr_closed
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 2667943217
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc83f2c0f7c32cfcb0f133c4c3100c303003c7cf1
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3ffbffef00fcfe0ffb0fef0f80fe33fb3fe
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 3307943217
noncomputable def c919tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0c83f2f0f4cfdf3f40f1c3c4c3100c3c30f0c703d
noncomputable def c919tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccfef3fbc33f0f80fe3fcbff230fb0fe
noncomputable def c919t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c919tl c919tr
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c919t⟩
theorem c919tl_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tl.values = true := by
  decide +kernel
theorem c919tr_closed : every (GhostNGram.checkLocal c919M c919S 1) c919tr.values = true := by
  decide +kernel
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c919tl c919tr (by decide +kernel) c919tl_closed c919tr_closed
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 2613543597
noncomputable def c920tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf1c03c730313cff3f3fcfc0c7f3f00cff333f0000c033f03cfc333fc
noncomputable def c920tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333fd3cff7c3fdc0ff4c3fd0cff4f0fdfc3f430fd3c0f7f03dcc3f403fd
noncomputable def c920tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c920tll c920tlr
noncomputable def c920trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f2303fb03f2ffff403f230fc83ffdcfff4cffd03ff70ffdf3ff4fffd
noncomputable def c920trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff3fffcff3f3c3fcfcff3c0fcfc3f3c30cf3c3fbf0fecc33ccfcf
noncomputable def c920tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246014) c920trl c920trr
noncomputable def c920t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c920tl c920tr
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c920t⟩
theorem c920tll_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tll.values = true := by
  decide +kernel
theorem c920tlr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tlr.values = true := by
  decide +kernel
theorem c920tl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c920tll c920tlr (by decide +kernel) c920tll_closed c920tlr_closed
theorem c920trl_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trl.values = true := by
  decide +kernel
theorem c920trr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920trr.values = true := by
  decide +kernel
theorem c920tr_closed : every (GhostNGram.checkLocal c920M c920S 2) c920tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246014) c920trl c920trr (by decide +kernel) c920trl_closed c920trr_closed
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 2) c920t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c920tl c920tr (by decide +kernel) c920tl_closed c920tr_closed
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 2632751217
noncomputable def c921tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3cb0fdc0f40fd30cb0f133c703100c303003c7cf1
noncomputable def c921tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfff3bc03f03c3cecf3bff2cfc8ff23038fce
noncomputable def c921t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c921tl c921tr
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c921t⟩
theorem c921tl_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tl.values = true := by
  decide +kernel
theorem c921tr_closed : every (GhostNGram.checkLocal c921M c921S 1) c921tr.values = true := by
  decide +kernel
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c921tl c921tr (by decide +kernel) c921tl_closed c921tr_closed
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 2635951217
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff200c8c320fc8cf1f3c40f100c3030c3c703d
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ffce300fc030f3b3ce00380cec338fce
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 2639151217
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc803dc0f4c32c3c4cf100c303003c7cf1
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf3f3bfceffc83cecf3bc03
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 2648751217
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf3df00f40f3d33cf4f0f1000c3c030003c4c03d
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33cf0030c33c33ce00fc833f2ccfcb33ce
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 2) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 2) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 2655151217
noncomputable def c925tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1c0c40f1c3c43f0cfc00f000c3030c3c0031
noncomputable def c925tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f203cb0f233cb0fdcff7ff1cfc4ff1c0f4c32
noncomputable def c925tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c925tll c925tlr
noncomputable def c925trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc0cf03ff3bc030c0c3cecf38c0e3fcbff23338fce
noncomputable def c925trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33c30fcc3cc0f003f00ff03cf0f
noncomputable def c925tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c925trl c925trr
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c925t⟩
theorem c925tll_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tll.values = true := by
  decide +kernel
theorem c925tlr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tlr.values = true := by
  decide +kernel
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c925tll c925tlr (by decide +kernel) c925tll_closed c925tlr_closed
theorem c925trl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925trl.values = true := by
  decide +kernel
theorem c925trr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925trr.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c925trl c925trr (by decide +kernel) c925trl_closed c925trr_closed
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 2664751217
noncomputable def c926tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc32f0c8cfdc0f7c3df3f70f133c7c3100c303003c7cf1
noncomputable def c926tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fffecff8ffef00ccfef3fbff2cfc8ff2f0f83fe
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c926t⟩
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tl.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 1) c926tr.values = true := by
  decide +kernel
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 1) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 2667951217
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfcb03d30cbc32c3c4cf100c303003c7cf1
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cffefffbc03f3f83feffcbc3e33fb3fe
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 2671151217
noncomputable def c928tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2f3c703d30cb0f100c303003c4cf1
noncomputable def c928tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccffffbc03333f3fe3fcbff20ff8ffe
noncomputable def c928t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c928tl c928tr
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c928t⟩
theorem c928tl_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tl.values = true := by
  decide +kernel
theorem c928tr_closed : every (GhostNGram.checkLocal c928M c928S 1) c928tr.values = true := by
  decide +kernel
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c928tl c928tr (by decide +kernel) c928tl_closed c928tr_closed
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 2680751217
noncomputable def c929tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfc7cf10fc70f100c303003c4cf1
noncomputable def c929tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff70fdffc703d03f43fd
noncomputable def c929tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c929tll c929tlr
noncomputable def c929tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc033ffbffe333c3fe33fbcfeffc83f2cfc8ff230fb3fe
noncomputable def c929t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c929tl c929tr
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c929t⟩
theorem c929tll_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tll.values = true := by
  decide +kernel
theorem c929tlr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tlr.values = true := by
  decide +kernel
theorem c929tl_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c929tll c929tlr (by decide +kernel) c929tll_closed c929tlr_closed
theorem c929tr_closed : every (GhostNGram.checkLocal c929M c929S 1) c929tr.values = true := by
  decide +kernel
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c929tl c929tr (by decide +kernel) c929tl_closed c929tr_closed
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 2683951217
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fc8c32c3f73fd0fc8cf1f3c40f100c3030c3c703d
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccffffbc03f33c3fecffb0fe30f80fe33f8ffe
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 2687151217
noncomputable def c931tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcb03f20c0c803fdc0ff73032300f4f0f1000f400f1000c3c030c03c400fd
noncomputable def c931tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3f3ccfcfc0f3f30cf00f3c0fcfc033cf0030033c33fe0c0f830feccff830cf
noncomputable def c931t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c931tl c931tr
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c931t⟩
theorem c931tl_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tl.values = true := by
  decide +kernel
theorem c931tr_closed : every (GhostNGram.checkLocal c931M c931S 2) c931tr.values = true := by
  decide +kernel
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 2) c931t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c931tl c931tr (by decide +kernel) c931tl_closed c931tr_closed
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 2690351217
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc0f333fff2cfc8ff2f00fcf230c8cf2c3c4030c0c40f1c0f43f2
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 2754351217
noncomputable def c933t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf300cff2ffcbc030fcb03230cb0f100c00f1c0f73f2
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c933t⟩
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  decide +kernel
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 2818351217
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc00fff2000fc03cfc8c320fcb0f100c00f1c0f4ff2
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 2946351257
noncomputable def c935tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c3c703d30cb03100c0c0cf0300f1
noncomputable def c935tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fff20fcb3f23fcbc03
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c935t⟩
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tl.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 1) c935tr.values = true := by
  decide +kernel
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 2946351277
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3203c70f1c0f4c0c00c000cc033c0c
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300fc03333cff230c83f2cfcbff2
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 2946351357
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d00f703d30f40f100c0c0cf0330f1
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333cff2f0c83f2cfcbff2
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 2946351397
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c8cf2c0f4c3203cb03103c7c0c00c0c0c00c70f1
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f303fc0fffcbc030fcb3f23fc800f
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 2946351477
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff00cccf3fc83f2cfcbff230cb0f1c0f7c3c00c0c3c03c7c32
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 2946351497
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fcbc0330cb0f1c0f7c3c00c0c3c03c43f2
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
