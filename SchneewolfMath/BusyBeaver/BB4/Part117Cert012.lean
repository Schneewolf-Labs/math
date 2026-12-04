import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part117
noncomputable def c1492M : Machine 4 := unpackMachine4 1190337457
noncomputable def c1492t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cfffe33cc3fec0c803e3ffbc3d0304c3df3f003030c0cfcf0040fd
noncomputable def c1492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1492t⟩
theorem c1492t_closed : every (GhostNGram.checkLocal c1492M c1492S 1) c1492t.values = true := by
  decide +kernel
noncomputable def c1492 : VerifiedNonhalting4 := ⟨c1492M,
  GhostNGram.check_neverHalts c1492M c1492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1492t_closed)⟩
noncomputable def c1493M : Machine 4 := unpackMachine4 1190337477
noncomputable def c1493tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40c130f7c3d33f3cfc00c0c30f0c3c01
noncomputable def c1493tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf33ffbffe33cfc3ef3f703200f83fe
noncomputable def c1493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1493tl c1493tr
noncomputable def c1493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1493t⟩
theorem c1493tl_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tl.values = true := by
  decide +kernel
theorem c1493tr_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493tr.values = true := by
  decide +kernel
theorem c1493t_closed : every (GhostNGram.checkLocal c1493M c1493S 1) c1493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1493tl c1493tr (by decide +kernel) c1493tl_closed c1493tr_closed
noncomputable def c1493 : VerifiedNonhalting4 := ⟨c1493M,
  GhostNGram.check_neverHalts c1493M c1493S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1493t_closed)⟩
noncomputable def c1494M : Machine 4 := unpackMachine4 1190337537
noncomputable def c1494tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf007cfc0ff0ffc30f00fc00c0c300fc0cfc
noncomputable def c1494tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3cc3fe3ffbffec0c803e0f04c3d03f40fe
noncomputable def c1494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1494tl c1494tr
noncomputable def c1494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1494t⟩
theorem c1494tl_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tl.values = true := by
  decide +kernel
theorem c1494tr_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494tr.values = true := by
  decide +kernel
theorem c1494t_closed : every (GhostNGram.checkLocal c1494M c1494S 1) c1494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1494tl c1494tr (by decide +kernel) c1494tl_closed c1494tr_closed
noncomputable def c1494 : VerifiedNonhalting4 := ⟨c1494M,
  GhostNGram.check_neverHalts c1494M c1494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1494t_closed)⟩
noncomputable def c1495M : Machine 4 := unpackMachine4 1190337557
noncomputable def c1495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f4c3df0f40fdf3f3c0100c0c3033f00c1
noncomputable def c1495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccffefff8cf3c0c803e0ff4ffdfff43fe
noncomputable def c1495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1495tl c1495tr
noncomputable def c1495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1495t⟩
theorem c1495tl_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tl.values = true := by
  decide +kernel
theorem c1495tr_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495tr.values = true := by
  decide +kernel
theorem c1495t_closed : every (GhostNGram.checkLocal c1495M c1495S 1) c1495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1495tl c1495tr (by decide +kernel) c1495tl_closed c1495tr_closed
noncomputable def c1495 : VerifiedNonhalting4 := ⟨c1495M,
  GhostNGram.check_neverHalts c1495M c1495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1495t_closed)⟩
noncomputable def c1496M : Machine 4 := unpackMachine4 1190337577
noncomputable def c1496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3fff8cf30ffb03200f8ffe30f7c010304cfc00c0c30f3f00fd
noncomputable def c1496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1496t⟩
theorem c1496t_closed : every (GhostNGram.checkLocal c1496M c1496S 1) c1496t.values = true := by
  decide +kernel
noncomputable def c1496 : VerifiedNonhalting4 := ⟨c1496M,
  GhostNGram.check_neverHalts c1496M c1496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1496t_closed)⟩
noncomputable def c1497M : Machine 4 := unpackMachine4 3814337217
noncomputable def c1497t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3fcf300f8cf30f3f0fd30f40fd030403030c3c01c307032
noncomputable def c1497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1497t⟩
theorem c1497t_closed : every (GhostNGram.checkLocal c1497M c1497S 1) c1497t.values = true := by
  decide +kernel
noncomputable def c1497 : VerifiedNonhalting4 := ⟨c1497M,
  GhostNGram.check_neverHalts c1497M c1497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1497t_closed)⟩
noncomputable def c1498M : Machine 4 := unpackMachine4 11494337217
noncomputable def c1498tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3fdfc3f433fd003f4303dfc0f4f0fdfc007f3f03c00433f0000c030303cfc000c1
noncomputable def c1498tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cf0cf3cf3cf3c3ccff3effcfbf0f303cfbc032000f8fffd03ff43ffdffff43f3e
noncomputable def c1498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1498tl c1498tr
noncomputable def c1498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1498t⟩
theorem c1498tl_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498tl.values = true := by
  decide +kernel
theorem c1498tr_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498tr.values = true := by
  decide +kernel
theorem c1498t_closed : every (GhostNGram.checkLocal c1498M c1498S 2) c1498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1498tl c1498tr (by decide +kernel) c1498tl_closed c1498tr_closed
noncomputable def c1498 : VerifiedNonhalting4 := ⟨c1498M,
  GhostNGram.check_neverHalts c1498M c1498S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1498t_closed)⟩
noncomputable def c1499M : Machine 4 := unpackMachine4 16614337217
noncomputable def c1499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccf3c0c803ef3cccfdf0f40fd030403030c3c0130f7cfd
noncomputable def c1499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1499t⟩
theorem c1499t_closed : every (GhostNGram.checkLocal c1499M c1499S 1) c1499t.values = true := by
  decide +kernel
noncomputable def c1499 : VerifiedNonhalting4 := ⟨c1499M,
  GhostNGram.check_neverHalts c1499M c1499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1499t_closed)⟩
noncomputable def c1500M : Machine 4 := unpackMachine4 23014337217
noncomputable def c1500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff4f3fd003f4f0fdfc3f400c10c0f4f001000c03030fc007f03d
noncomputable def c1500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffcf0f3fc3cc33ffffff7c03203ff43ffd3fff4003e
noncomputable def c1500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c1500tl c1500tr
noncomputable def c1500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1500t⟩
theorem c1500tl_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tl.values = true := by
  decide +kernel
theorem c1500tr_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500tr.values = true := by
  decide +kernel
theorem c1500t_closed : every (GhostNGram.checkLocal c1500M c1500S 2) c1500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c1500tl c1500tr (by decide +kernel) c1500tl_closed c1500tr_closed
noncomputable def c1500 : VerifiedNonhalting4 := ⟨c1500M,
  GhostNGram.check_neverHalts c1500M c1500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1500t_closed)⟩
noncomputable def c1501M : Machine 4 := unpackMachine4 3811953217
noncomputable def c1501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x200f83fd03f70fdcff70c100f700100c0c30030703d
noncomputable def c1501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cf3f3cccf033f0cf0f3f3f33fcf0f330cc0f30fccc0f
noncomputable def c1501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1501tl c1501tr
noncomputable def c1501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1501t⟩
theorem c1501tl_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tl.values = true := by
  decide +kernel
theorem c1501tr_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501tr.values = true := by
  decide +kernel
theorem c1501t_closed : every (GhostNGram.checkLocal c1501M c1501S 1) c1501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1501tl c1501tr (by decide +kernel) c1501tl_closed c1501tr_closed
noncomputable def c1501 : VerifiedNonhalting4 := ⟨c1501M,
  GhostNGram.check_neverHalts c1501M c1501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1501t_closed)⟩
noncomputable def c1502M : Machine 4 := unpackMachine4 2980753217
noncomputable def c1502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f000f00300fb0fd000b03e33040c1c304c3000c3030c0040fd
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c1502t⟩
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 1) c1502t.values = true := by
  decide +kernel
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 3748753217
noncomputable def c1503t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f00c3c30c2000f8c0330030400fd000c03030300070002
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c1503t⟩
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503t.values = true := by
  decide +kernel
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 3812753217
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8033cff70fd0ff4002c0f70c100f700100c0c3003040fd
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf3cfcf333c0cfc33c3cf3fcc3f3cfcf0f330cc0f333ccc0f
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 2597873237
noncomputable def c1505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330700103070c103c30f000c303030c0c0c
noncomputable def c1505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f03e03fb0fec3f4032cf04fc103f403e
noncomputable def c1505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c1505tl c1505tr
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1505t⟩
theorem c1505tl_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tl.values = true := by
  decide +kernel
theorem c1505tr_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505tr.values = true := by
  decide +kernel
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c1505tl c1505tr (by decide +kernel) c1505tl_closed c1505tr_closed
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 2597873257
noncomputable def c1506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c3070f000c0c3003c0c0c
noncomputable def c1506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec3f80323f040fdc3f403e
noncomputable def c1506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1506tl c1506tr
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1506t⟩
theorem c1506tl_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tl.values = true := by
  decide +kernel
theorem c1506tr_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506tr.values = true := by
  decide +kernel
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1506tl c1506tr (by decide +kernel) c1506tl_closed c1506tr_closed
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 2597873337
noncomputable def c1507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc1c30700c303300103c30f000c303030c000c
noncomputable def c1507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fe303c03ec0f80fe03f70fd0f073c13f04032
noncomputable def c1507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1507tl c1507tr
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1507t⟩
theorem c1507tl_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tl.values = true := by
  decide +kernel
theorem c1507tr_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507tr.values = true := by
  decide +kernel
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1507tl c1507tr (by decide +kernel) c1507tl_closed c1507tr_closed
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 2597873377
noncomputable def c1508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c3070f000c0c3003c0c0c
noncomputable def c1508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc0f80fec3f80323f040fdc3f403e
noncomputable def c1508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1508tl c1508tr
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1508t⟩
theorem c1508tl_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tl.values = true := by
  decide +kernel
theorem c1508tr_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508tr.values = true := by
  decide +kernel
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1508tl c1508tr (by decide +kernel) c1508tl_closed c1508tr_closed
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 2597873397
noncomputable def c1509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0700103070c1c3c0c0c00c0c3003c0001
noncomputable def c1509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303f0fe003f00f00c803e3f040fdc3f40fe
noncomputable def c1509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1509tl c1509tr
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1509t⟩
theorem c1509tl_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tl.values = true := by
  decide +kernel
theorem c1509tr_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509tr.values = true := by
  decide +kernel
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1509tl c1509tr (by decide +kernel) c1509tl_closed c1509tr_closed
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 2597873437
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c1cf0700103070c103c30f000c0c30f0c0c3c
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c03e03fb0fe33f7cfdff040fdc3f4032
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 2597873477
noncomputable def c1511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c1cf040c1f3f3001c3070f030f3c3000c0c3003c0cfc
noncomputable def c1511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c0fe00fbc3ec3fbcfd00cb0fdff040fd33f7c32
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1511t⟩
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tl.values = true := by
  decide +kernel
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tr.values = true := by
  decide +kernel
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 2597873537
noncomputable def c1512tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c1ccf04c0fc3000400c10cfc333f0000c03030303c3303c
noncomputable def c1512tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3c300fcc03c33cfc00c8003e303f40ffd33ff4c0fe
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1512t⟩
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tl.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512tr.values = true := by
  decide +kernel
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 2) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 2597873557
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c3070f000c0c3003c0c3c
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec3f80323f040fdc3f403e
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 2597873577
noncomputable def c1514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c3070f000c0c3003c0c3c
noncomputable def c1514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec3f80323f040fdc3f403e
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1514t⟩
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tl.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tr.values = true := by
  decide +kernel
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 2598193237
noncomputable def c1515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0040c10f333cc3f300ccc33000c00c0c30c030ccc
noncomputable def c1515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff8c0f3fc803e0ffb0f20fc803203f70fd03cb3f2
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1515t⟩
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tl.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tr.values = true := by
  decide +kernel
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 2598193257
noncomputable def c1516tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f400c1003f733cc000c030300cf30c001
noncomputable def c1516tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc03ccffe0c03c003e303c833f2ccfc80ffe
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1516t⟩
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tl.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tr.values = true := by
  decide +kernel
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 2598193277
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcb032c3040fdc3f4fccc004c0c00c0c3033300c1
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33fe303f03ec3f83fecfc8ff2c3c8cf20fc803e
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 2598193337
noncomputable def c1518tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x10755a799048621d569e6428e7404556910a39d00001a4428e7401d56910a39d55155a4412129569e4ce0484a01a793388a128069e4ce0000055a793100000000000c0001090000030028e7400006872284a55a79338
noncomputable def c1518tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2188945568d7800485569e4e2218891d568d7886224001a35e001091d568d7800425155a35e2128e1d569e7484a39155a79d2286245569e6400011155a7990486245569e6484a38001a79d0010900068d78
noncomputable def c1518tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 607351817543268) c1518tlll c1518tllr
noncomputable def c1518tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x8a188068d8494000455a3612500010068d8494000069e4c4010001000038494486201a361251212800001004011955155a948626554556a50011901155a940046401d56a52189900755a948626404556a5000000000c401
noncomputable def c1518tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x45ca00068e7989728001a39e4484a55154e6912128045539a6284a01154e698a129545539a6284a00000e691212801d539a618a169e4e2298a189568d8494012169e4e22912128000039a6284a00754e69
noncomputable def c1518tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 79587180765477) c1518tlrl c1518tlrr
noncomputable def c1518tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 590031159268232) c1518tll c1518tlr
noncomputable def c1518trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x8628401d594a801170115652a8a1280007544800040000090e121280007544801210075652a84a1000001c08486269e4d7858a189a7935e1625ca45568e7989728755a39e445ca45568e7900011a7935e16128e00000702
noncomputable def c1518trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x486201a7894e8a188069e253a25ca4554553a89728755154e845ca4554553a00010069e253845ca0004553a89728001154e8484a0001d53a0045d545594aa18975515652a8a128000754e845ca1d54553a
noncomputable def c1518trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 589986790729002) c1518trll c1518trlr
noncomputable def c1518trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1728e0115516a5ca39545545a9728e0000116a121891565657a28624559595e5ca3801d545aa128e1d545d5684a391551755a128e0001dd5612189569e253a286255a7894e84a380011755800044559595e
noncomputable def c1518trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x11755a78a4f8625d569e293c011701a78a4f00485155a28de18a145568a378625c069e293e18a100068a3700484755a28dc012100000a0f121887565661a28621d59598600484001a28de18a11d568a37
noncomputable def c1518trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 17672264070) c1518trrl c1518trrr
noncomputable def c1518tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 18616912206) c1518trl c1518trr
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 76734377922169) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 6 0x1569e01a79155a1d568001a5515404550075515511d54400110001c0000), (unpackWindows 13 3 6 0x228621218a18a10048618970045e128e8a128484a8972845ca000100000), c1518t⟩
theorem c1518tlll_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tlll.values = true := by
  decide +kernel
theorem c1518tllr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tllr.values = true := by
  decide +kernel
theorem c1518tll_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 607351817543268) c1518tlll c1518tllr (by decide +kernel) c1518tlll_closed c1518tllr_closed
theorem c1518tlrl_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tlrl.values = true := by
  decide +kernel
theorem c1518tlrr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tlrr.values = true := by
  decide +kernel
theorem c1518tlr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 79587180765477) c1518tlrl c1518tlrr (by decide +kernel) c1518tlrl_closed c1518tlrr_closed
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 590031159268232) c1518tll c1518tlr (by decide +kernel) c1518tll_closed c1518tlr_closed
theorem c1518trll_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518trll.values = true := by
  decide +kernel
theorem c1518trlr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518trlr.values = true := by
  decide +kernel
theorem c1518trl_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 589986790729002) c1518trll c1518trlr (by decide +kernel) c1518trll_closed c1518trlr_closed
theorem c1518trrl_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518trrl.values = true := by
  decide +kernel
theorem c1518trrr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518trrr.values = true := by
  decide +kernel
theorem c1518trr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 17672264070) c1518trrl c1518trrr (by decide +kernel) c1518trrl_closed c1518trrr_closed
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 18616912206) c1518trl c1518trr (by decide +kernel) c1518trl_closed c1518trr_closed
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 2) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 76734377922169) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 2598193377
noncomputable def c1519tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff4cffd0030400fd303f433ccccf3033f0000c03030ccfc0c001
noncomputable def c1519tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3f33cf33ff8300fcc03c0f3e33cfb33f2303c833f2000f80ffe
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1519t⟩
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tl.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519tr.values = true := by
  decide +kernel
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 2) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 2598193397
noncomputable def c1520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd00c83c103070c103f4fcc0004c0c00c0c303333001
noncomputable def c1520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fcc3f00fcff800f303c03e03fb3f2c3c83f23fc83fe
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1520t⟩
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tl.values = true := by
  decide +kernel
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520tr.values = true := by
  decide +kernel
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 1) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 2598193437
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f4cfdc30700103040fd3ff0cfcf3f3c3000c0c30f0f3ffc
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f3ff83fecffbffeffcb3f23fcb0f200c80f20fc803e
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 2598193457
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f700320030400fd3c3f7f3fc3000433fc000c030303cff3c001
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ffc03c3ffe3fffbfffefcfc8003ef03c833f23cfc80ffe
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 2) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 2598193477
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc8cfdf3f40fd03070c1c3f7ffcf3f0ffcf0f003030c3c3033f3001
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fffe303f3fef3f83fe3ffbc3effc803ecfc80f2c3c83f23fc8cfe
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 2598193537
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0010cff00ffc0fff030fc000c0303003fc003fc
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f000f803fe03ff8c0f203f0400fdc00c833f2
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 2) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 2598193557
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ff400fd303f40ffdccff0c001000c030300cff000c1
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccf3c300fcc03c33cf000f80ffe303c833f2ccfc8cffe
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 2) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 2982353217
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f700c130304c001000c030300ccc000c1
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3cc0c30c03c003e033f70cfdc00cb003e
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xccc00), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 2) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 3110353217
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303fd303f403fd003f4033dc0cf700fdc0304c001003073030000c030300c3c0c03d
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf0333f0ccfcc03c30c30c03c30cfcc00c033ec0cf8003e0cccb3332300f8c0c3
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x330ccc00), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 2) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 3174353217
noncomputable def c1528tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x842100e6c200003820008000163890a0007bba0000000c80400200039ad00000000600045800018024d8000080404800eea61
noncomputable def c1528tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4800f7753012603bb0cc0021eeec430008776213c93600077130001872100c0003b0e4030126000183c0005dd8713
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 59802627) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2eec00f7761c7bb807761c8721084200038000), (unpackWindows 5 3 5 0x93012049b00020000), c1528t⟩
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tl.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528tr.values = true := by
  decide +kernel
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 2) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 59802627) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 3622353217
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303f400c1003f733f0000c030300cfc0c001
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf3f300f0cf3cc0f333ff70032000f8300f
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 2) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 3814353217
noncomputable def c1530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3200f83fd03f70fdcff70c100f700100c0c30030703d
noncomputable def c1530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3cfcfc33cccf0f3cff3303c3f303cf0f3cfcc0cf
noncomputable def c1530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1530tl c1530tr
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1530t⟩
theorem c1530tl_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tl.values = true := by
  decide +kernel
theorem c1530tr_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530tr.values = true := by
  decide +kernel
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1530tl c1530tr (by decide +kernel) c1530tl_closed c1530tr_closed
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 5092753217
noncomputable def c1531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8c33303c0fd00c0c300307002
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1531t⟩
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  decide +kernel
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 3877873217
noncomputable def c1532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cccf00fb3fdc0cb03ec3f70c103f4cf000c0c3003043fd
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1532t⟩
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  decide +kernel
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 3878193297
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc032303c800fdc03f700320cf3000c1000c030300c33300c1
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033f0ffe3003c300f00ffb03fe0cfc8003ec00f80ffe
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xccc00), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 2) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 3878193497
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ffff8c0f0ffbcf200f8ffec0c80c103f4cfc00c0c30f3f0cf2
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 4390353217
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fdc3f40c100c0c3033c30c1
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333ccc3303c33ec0c803ec0fb33e
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 4966353217
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cccfc0fb03200f8cf30ff40fdc3f40c100c0c30c3073fd
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 5925873217
noncomputable def c1537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f4c0100c0c3033c00c1
noncomputable def c1537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f00f303c033cff703200fb033
noncomputable def c1537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1537tl c1537tr
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1537t⟩
theorem c1537tl_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tl.values = true := by
  decide +kernel
theorem c1537tr_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537tr.values = true := by
  decide +kernel
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1537tl c1537tr (by decide +kernel) c1537tl_closed c1537tr_closed
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 6308753217
noncomputable def c1538t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f033cc300f03cccc03300ccc00f300f0830c20330800c1000c03030003f4003e
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c1538t⟩
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538t.values = true := by
  decide +kernel
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 6310353217
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf303c0cf0fcc033c0cc00f0fc80f233c80c100c0c3003f403e
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 7717873257
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304c0c0007001c3c000c00c0c3003c300c
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c03e03fb0fe03f70fd0f073c13f04032
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 7717873457
noncomputable def c1541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc30733c30040c100f303c00c0c3033c033c
noncomputable def c1541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf00fb03e303f3fd03f70fd0ff7032
noncomputable def c1541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1541tl c1541tr
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1541t⟩
theorem c1541tl_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tl.values = true := by
  decide +kernel
theorem c1541tr_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541tr.values = true := by
  decide +kernel
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1541tl c1541tr (by decide +kernel) c1541tl_closed c1541tr_closed
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 9189873217
noncomputable def c1542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f703d0cf733d03070c100c0c3033c003d
noncomputable def c1542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf300ccc3303c03e0ff73fdc0cb03e
noncomputable def c1542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1542tl c1542tr
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1542t⟩
theorem c1542tl_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tl.values = true := by
  decide +kernel
theorem c1542tr_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542tr.values = true := by
  decide +kernel
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1542tl c1542tr (by decide +kernel) c1542tl_closed c1542tr_closed
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 9379313597
noncomputable def c1543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf433c030403d3cc0cf000c0c300cc003c
noncomputable def c1543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333ccc3303cf0f300cf030ff403e0cf80c3
noncomputable def c1543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1543tl c1543tr
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1543t⟩
theorem c1543tl_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tl.values = true := by
  decide +kernel
theorem c1543tr_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543tr.values = true := by
  decide +kernel
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1543tl c1543tr (by decide +kernel) c1543tl_closed c1543tr_closed
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 9765873217
noncomputable def c1544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcf40fdf0f433d3cf7c010304cf000c0c30f3c003d
noncomputable def c1544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ccf3f3ccc0f00f8c333ff7ffdc0cbc33
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1544t⟩
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tl.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tr.values = true := by
  decide +kernel
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 9830353217
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f4cfd0cf4f3dfcf403d30f7c3000c0c300307c3d
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcf3303fc0f30cfc33f0c803ef0f8cf3
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 10211633217
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f033c0c200f8c33030403d00c0c300c040fd
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 10211793217
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f033c0c200f8c33030403d00c0c300c040fd
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 1) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 10212273217
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd030833d030403d03f4cf03fc033000c0c303cc0301
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3c3c0cf333ccf33fccc3300f833e3cccc0f
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 1) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 10213233217
noncomputable def c1549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc803e3ff40fd33f40f20cf403d30f430100c0c300304f3d
noncomputable def c1549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccf033cccf0f3fff3303fcf3f0cccf33fcfc0f
noncomputable def c1549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1549tl c1549tr
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1549t⟩
theorem c1549tl_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tl.values = true := by
  decide +kernel
theorem c1549tr_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549tr.values = true := by
  decide +kernel
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1549tl c1549tr (by decide +kernel) c1549tl_closed c1549tr_closed
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 12325873217
noncomputable def c1550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdc0c8f0103040fd33c0ff000c0c303cc0c01
noncomputable def c1550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3cc0f0c3cf0f0cf8033c3cb3f200f800f
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1550t⟩
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tl.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550tr.values = true := by
  decide +kernel
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 12708273217
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c103f4f3000c0c300cc0cf0
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30f3c3c00f00f833e00ccc0f
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 1) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 12709393217
noncomputable def c1552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c03300f8c3e003c0fd33f7c3000c0c3003040f2
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1552t⟩
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  decide +kernel
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 16611953217
noncomputable def c1553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33c00803e3ff4cfdf3f7ffd03f70c1f0f7c0100c0c3003070fd
noncomputable def c1553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff30fcff3ffcc3f303cf0f3cfcfc3f
noncomputable def c1553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c1553tl c1553tr
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1553t⟩
theorem c1553tl_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tl.values = true := by
  decide +kernel
theorem c1553tr_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553tr.values = true := by
  decide +kernel
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c1553tl c1553tr (by decide +kernel) c1553tl_closed c1553tr_closed
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 16612753217
noncomputable def c1554t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccfff0cc03e30ccc3f03f4c3df0f7c0100c0c300307002
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1554t⟩
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 1) c1554t.values = true := by
  decide +kernel
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 15461873217
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fdc304cc1f307cf0f004c3000c303033c00c1
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ff03ef00cc3ffff70320ff73fd3ff403e
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 1) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 15589873217
noncomputable def c1556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1f0f7cf000c0c3033c3c01
noncomputable def c1556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33fc03e3ff7ffdc0cbc03
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1556t⟩
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tl.values = true := by
  decide +kernel
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556tr.values = true := by
  decide +kernel
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 1) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 15653873217
noncomputable def c1557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd0ff70c1f0f40fdf3c3c0100c0c3033c00c1
noncomputable def c1557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc0330fccff00f80033ff7ffdc0cb003
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1557t⟩
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tl.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557tr.values = true := by
  decide +kernel
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 1) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 15845873217
noncomputable def c1558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0304c3df0f7cf000c0c3033c3c01
noncomputable def c1558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33fc03e3ff7ffdc0cbc03
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1558t⟩
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tl.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558tr.values = true := by
  decide +kernel
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 1) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 15909873217
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f40c1f0f40fd33c3cf000c0c30f0c3c01
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0330ffc3f00f8c3e3ff7ffdc0cbc3e
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 15973873217
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0307c3d03f7cf000c0c3033c3c01
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc03fff703200f8c3f
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 16101873217
noncomputable def c1561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40c1f0f40fd33c3cf000c0c30f0c3c01
noncomputable def c1561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc3ff0fccffc0c803e0ff4ffdfff7c33
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1561t⟩
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tl.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tr.values = true := by
  decide +kernel
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 16165873217
noncomputable def c1562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1f0f7cf000c0c3033c3c01
noncomputable def c1562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33fc03e3ff7ffdc0cbc33
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1562t⟩
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tl.values = true := by
  decide +kernel
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562tr.values = true := by
  decide +kernel
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 16293873217
noncomputable def c1563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1f0f7cf000c0c3033c3c01
noncomputable def c1563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33fc03e3ff7ffdc0cbc33
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1563t⟩
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tl.values = true := by
  decide +kernel
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563tr.values = true := by
  decide +kernel
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 1) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 16485873217
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfdf3c3c0100c0c3033c00c1
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fc03e3ff7ffdc0cbc33
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 16613873217
noncomputable def c1565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40c1f0f7cf000c0c3033c3c01
noncomputable def c1565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fcc3f33fc03e3ff7ffdc0cbc33
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1565t⟩
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tl.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565tr.values = true := by
  decide +kernel
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 15398193237
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf0040c1c304ccc00c0c30c033ccc
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fcff8ffefff803ec0c8cf2f3c83fe
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 15398193277
noncomputable def c1567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03070c103f7ccc00c0c303333c01
noncomputable def c1567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3fcff8ffefffb03e33cbcf200f83fe
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1567t⟩
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tl.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567tr.values = true := by
  decide +kernel
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 1) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 15398193297
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40c1c3040fdf330c0100c0c303333c01
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f3ffbffec0fc3fe33cbcf200fb3fe
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 15398193337
noncomputable def c1569tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x44c71a6d8277e78c71509dfc631c5401127c69b609df8007c5400000000600044800018000018d5a6409df80f1c54
noncomputable def c1569tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2634dea50000000c8040006ad32010008000fa9404ec638d7c00091c6add004e80f8d7c013a78e35f09d58000201
noncomputable def c1569tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 569486196) c1569tll c1569tlr
noncomputable def c1569trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9d580f1aba013a03d7eb804e9e35fae013b18d7eb8002000048e275678e1da49d5c638769eac80000e089d58007a92
noncomputable def c1569trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4ec71a5b7eadd18c638804e800058f013a7c696dfab700f18e2275718c6ae800263564ceeadc001e38bab71e318e2
noncomputable def c1569tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 675817921210) c1569trl c1569trr
noncomputable def c1569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 675787278185) c1569tl c1569tr
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x11c68f8d46383c7003e31ab46313c6203c40038000), (unpackWindows 4 3 5 0x13a4eac0020000), c1569t⟩
theorem c1569tll_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tll.values = true := by
  decide +kernel
theorem c1569tlr_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tlr.values = true := by
  decide +kernel
theorem c1569tl_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 569486196) c1569tll c1569tlr (by decide +kernel) c1569tll_closed c1569tlr_closed
theorem c1569trl_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569trl.values = true := by
  decide +kernel
theorem c1569trr_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569trr.values = true := by
  decide +kernel
theorem c1569tr_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 675817921210) c1569trl c1569trr (by decide +kernel) c1569trl_closed c1569trr_closed
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 2) c1569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 675787278185) c1569tl c1569tr (by decide +kernel) c1569tl_closed c1569tr_closed
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 15398193397
noncomputable def c1570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f70323307cc103f7c010304ccc00c0c30f3330c1
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3f30fc33fccff3fe3ffb03ef3c803e0ffbffe
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1570t⟩
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 15398193437
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c0103040fdf0f0cfc00c0c30f0c3cfc
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3ffbffe30fc03ec0c8cf2f3c83fe
noncomputable def c1571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1571tl c1571tr
noncomputable def c1571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1571t⟩
theorem c1571tl_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tl.values = true := by
  decide +kernel
theorem c1571tr_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571tr.values = true := by
  decide +kernel
theorem c1571t_closed : every (GhostNGram.checkLocal c1571M c1571S 1) c1571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1571tl c1571tr (by decide +kernel) c1571tl_closed c1571tr_closed
noncomputable def c1571 : VerifiedNonhalting4 := ⟨c1571M,
  GhostNGram.check_neverHalts c1571M c1571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1571t_closed)⟩
noncomputable def c1572M : Machine 4 := unpackMachine4 15398193477
noncomputable def c1572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40c103f4cfd33f3cfc00c0c30f0c3c01
noncomputable def c1572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f3ffbffe30ffc3e33cbcf200f83fe
noncomputable def c1572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1572tl c1572tr
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1572t⟩
theorem c1572tl_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tl.values = true := by
  decide +kernel
theorem c1572tr_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572tr.values = true := by
  decide +kernel
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1572tl c1572tr (by decide +kernel) c1572tl_closed c1572tr_closed
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 15398193497
noncomputable def c1573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffffe30fc3fef3c803e3ffb03203040fdf3f003030c0cfcf004cf2
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1573t⟩
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  decide +kernel
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 15398193537
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf007cfc0ff0ffc30f00fc00c0c300fc0cfc
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe30fc0fe0ff8ffe33cbcf20f040fdc0c803e
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 15398193597
noncomputable def c1575tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c80fd33f7cfdf3f3c0100c0c3033f00c1
noncomputable def c1575tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3f0ffcfff3ffbffef3c803e0ff8c3f
noncomputable def c1575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1575tl c1575tr
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1575t⟩
theorem c1575tl_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tl.values = true := by
  decide +kernel
theorem c1575tr_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575tr.values = true := by
  decide +kernel
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1575tl c1575tr (by decide +kernel) c1575tl_closed c1575tr_closed
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 15910353217
noncomputable def c1576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff7ffdf3f40fd33f43fd0307cf0f007c3000c0c3033c3c3d
noncomputable def c1576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3fcc3f330fcc3f0fcf3efcfbc3e00f8c3e0cfbc03
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1576t⟩
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tl.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576tr.values = true := by
  decide +kernel
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 1) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 15974353217
noncomputable def c1577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd3307cc103f40c100c0c30f0070c1
noncomputable def c1577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cffcc300fb03e330cc3f
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1577t⟩
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tl.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tr.values = true := by
  decide +kernel
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 16486353217
noncomputable def c1578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd0307c3d00c0c30f0040fd
noncomputable def c1578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fccf3c0c803ef0cfcf3
noncomputable def c1578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1578tl c1578tr
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1578t⟩
theorem c1578tl_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tl.values = true := by
  decide +kernel
theorem c1578tr_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578tr.values = true := by
  decide +kernel
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1578tl c1578tr (by decide +kernel) c1578tl_closed c1578tr_closed
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 16614353217
noncomputable def c1579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcc3f33cfcf3f0ff03233f7cfd030403030c3c0103f403e
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1579t⟩
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 1) c1579t.values = true := by
  decide +kernel
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 17699953217
noncomputable def c1580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd33c3cf000c0c30f0c00c1
noncomputable def c1580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffc3efff7c0200fb033
noncomputable def c1580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1580tl c1580tr
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1580t⟩
theorem c1580tl_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tl.values = true := by
  decide +kernel
theorem c1580tr_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580tr.values = true := by
  decide +kernel
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 1) c1580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1580tl c1580tr (by decide +kernel) c1580tl_closed c1580tr_closed
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 16676273597
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03040fd33f4c3c00c0c30f0c3c3c
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f00f8c3ef0fbc3f
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 1) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 16677873597
noncomputable def c1582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdf0c80c103f4cfdf0f0cfc00c0c30f0c3cfc
noncomputable def c1582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30ffc3ff0f8cfef3f8cff
noncomputable def c1582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1582tl c1582tr
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1582t⟩
theorem c1582tl_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tl.values = true := by
  decide +kernel
theorem c1582tr_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582tr.values = true := by
  decide +kernel
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1582tl c1582tr (by decide +kernel) c1582tl_closed c1582tr_closed
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 16678193257
noncomputable def c1583tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300320030400fdf03f4f3cc000c030303c033c001
noncomputable def c1583tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303f0fffb3ffe0c0fc30fef03c8f3f2000fb30fe
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0xfcc3f00), c1583t⟩
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tl.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583tr.values = true := by
  decide +kernel
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 2) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 18149873217
noncomputable def c1584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffc03c0c803e30fcffd03f43fdf3c003030c0cf00307ffd
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1584t⟩
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  decide +kernel
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 18339313377
noncomputable def c1585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03ef00c0c100c0c3030300fd
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1585t⟩
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  decide +kernel
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 18339313577
noncomputable def c1586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fef00c0c100c0c3030f00fd
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1586t⟩
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  decide +kernel
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 18725873217
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40c103f7cf000c0c3033c3c01
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc33fff703200f8c3f
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 18979313377
noncomputable def c1588tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40c103f43fdf3c0ccc00c0c3033c3ccc
noncomputable def c1588tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fff3e00f833e3cfbc33
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1588t⟩
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tl.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588tr.values = true := by
  decide +kernel
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 1) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 18979313577
noncomputable def c1589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f83fef0cc0c100c0c3033f00fd
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1589t⟩
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 1) c1589t.values = true := by
  decide +kernel
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 21731313257
noncomputable def c1590tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf4c03d03f3000c103f0400cc0c33003f0000c030300cfc003cc
noncomputable def c1590tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ff0cffc303f003fcc0ff00ff8303300ff40ffd000fb3033
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1590t⟩
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tl.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tr.values = true := by
  decide +kernel
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 20515473357
noncomputable def c1591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3f03f400203080010c0400c00c0c3003300c1
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1591t⟩
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  decide +kernel
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 20515793357
noncomputable def c1592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f40c200f830100c0c3003300c1
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1592t⟩
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 1) c1592t.values = true := by
  decide +kernel
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 20516273357
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3040cc0f303013cc0cf000c0c300cc0ff0
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff30fcf3f33fc03e0ff40c20f0833e
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 20517553357
noncomputable def c1594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f40f200f830100c0c3003300c1
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1594t⟩
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  decide +kernel
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 20515633377
noncomputable def c1595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc30200f80c100c0c3003300fd
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1595t⟩
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  decide +kernel
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 20517233377
noncomputable def c1596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c133070cc00c0c3003300c1
noncomputable def c1596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03ec0f8f32c3f4332cccbf32
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1596t⟩
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  decide +kernel
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 20643313397
noncomputable def c1597t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e0c0c0c100c0c3003300fd
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1597t⟩
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  decide +kernel
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 21283313397
noncomputable def c1598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c133070cc00c0c3003300c1
noncomputable def c1598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcf33fccc333c3f403ec0fb333
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1598t⟩
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tl.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tr.values = true := by
  decide +kernel
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
noncomputable def c1599M : Machine 4 := unpackMachine4 21091313457
noncomputable def c1599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03f403ef00c0c100c0c3003f0c3d
noncomputable def c1599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1599t⟩
theorem c1599t_closed : every (GhostNGram.checkLocal c1599M c1599S 1) c1599t.values = true := by
  decide +kernel
noncomputable def c1599 : VerifiedNonhalting4 := ⟨c1599M,
  GhostNGram.check_neverHalts c1599M c1599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1599t_closed)⟩
noncomputable def c1600M : Machine 4 := unpackMachine4 21731313457
noncomputable def c1600tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f4ffcfff00c133f3cfc00c0c3003f03fc
noncomputable def c1600tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33fc03e03f4cfdf3f7c33
noncomputable def c1600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1600tl c1600tr
noncomputable def c1600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1600t⟩
theorem c1600tl_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tl.values = true := by
  decide +kernel
theorem c1600tr_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600tr.values = true := by
  decide +kernel
theorem c1600t_closed : every (GhostNGram.checkLocal c1600M c1600S 1) c1600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1600tl c1600tr (by decide +kernel) c1600tl_closed c1600tr_closed
noncomputable def c1600 : VerifiedNonhalting4 := ⟨c1600M,
  GhostNGram.check_neverHalts c1600M c1600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1600t_closed)⟩
noncomputable def c1601M : Machine 4 := unpackMachine4 20515633577
noncomputable def c1601t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c200f80c100c0c3003f00fd
noncomputable def c1601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1601t⟩
theorem c1601t_closed : every (GhostNGram.checkLocal c1601M c1601S 1) c1601t.values = true := by
  decide +kernel
noncomputable def c1601 : VerifiedNonhalting4 := ⟨c1601M,
  GhostNGram.check_neverHalts c1601M c1601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1601t_closed)⟩
noncomputable def c1602M : Machine 4 := unpackMachine4 20517233577
noncomputable def c1602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f0fc803e0ff80c103f40fc00c0c3033f0cfd
noncomputable def c1602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1602t⟩
theorem c1602t_closed : every (GhostNGram.checkLocal c1602M c1602S 1) c1602t.values = true := by
  decide +kernel
noncomputable def c1602 : VerifiedNonhalting4 := ⟨c1602M,
  GhostNGram.check_neverHalts c1602M c1602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1602t_closed)⟩
noncomputable def c1603M : Machine 4 := unpackMachine4 20643313597
noncomputable def c1603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc03e0f0c0c100c0c3003f00fd
noncomputable def c1603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1603t⟩
theorem c1603t_closed : every (GhostNGram.checkLocal c1603M c1603S 1) c1603t.values = true := by
  decide +kernel
noncomputable def c1603 : VerifiedNonhalting4 := ⟨c1603M,
  GhostNGram.check_neverHalts c1603M c1603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1603t_closed)⟩
noncomputable def c1604M : Machine 4 := unpackMachine4 21283313597
noncomputable def c1604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f4ffc03043c130f00fc00c0c300fc0cfc
noncomputable def c1604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0fff3fc3ff0fccc3f00f80fe0ffbc3f
noncomputable def c1604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1604tl c1604tr
noncomputable def c1604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1604t⟩
theorem c1604tl_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tl.values = true := by
  decide +kernel
theorem c1604tr_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604tr.values = true := by
  decide +kernel
theorem c1604t_closed : every (GhostNGram.checkLocal c1604M c1604S 1) c1604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1604tl c1604tr (by decide +kernel) c1604tl_closed c1604tr_closed
noncomputable def c1604 : VerifiedNonhalting4 := ⟨c1604M,
  GhostNGram.check_neverHalts c1604M c1604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1604t_closed)⟩
noncomputable def c1605M : Machine 4 := unpackMachine4 23077873257
noncomputable def c1605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c1c0040c1c3070f000c0c3003c0c0c
noncomputable def c1605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fec3f80323f040fdc3f403e
noncomputable def c1605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c1605tl c1605tr
noncomputable def c1605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1605t⟩
theorem c1605tl_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tl.values = true := by
  decide +kernel
theorem c1605tr_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605tr.values = true := by
  decide +kernel
theorem c1605t_closed : every (GhostNGram.checkLocal c1605M c1605S 1) c1605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c1605tl c1605tr (by decide +kernel) c1605tl_closed c1605tr_closed
noncomputable def c1605 : VerifiedNonhalting4 := ⟨c1605M,
  GhostNGram.check_neverHalts c1605M c1605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1605t_closed)⟩
noncomputable def c1606M : Machine 4 := unpackMachine4 23078193257
noncomputable def c1606tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4c0010030400fdcc03033cc000c030300c03333cc
noncomputable def c1606tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0fc0ffe33ff8303f000f800fe303c833f2ccfc8c0fe
noncomputable def c1606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c1606tl c1606tr
noncomputable def c1606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c1606t⟩
theorem c1606tl_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tl.values = true := by
  decide +kernel
theorem c1606tr_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606tr.values = true := by
  decide +kernel
theorem c1606t_closed : every (GhostNGram.checkLocal c1606M c1606S 2) c1606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c1606tl c1606tr (by decide +kernel) c1606tl_closed c1606tr_closed
noncomputable def c1606 : VerifiedNonhalting4 := ⟨c1606M,
  GhostNGram.check_neverHalts c1606M c1606S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1606t_closed)⟩
noncomputable def c1607M : Machine 4 := unpackMachine4 23076753477
noncomputable def c1607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ff00803e03f80c100c0c3030f00fd
noncomputable def c1607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1607t⟩
theorem c1607t_closed : every (GhostNGram.checkLocal c1607M c1607S 1) c1607t.values = true := by
  decide +kernel
noncomputable def c1607 : VerifiedNonhalting4 := ⟨c1607M,
  GhostNGram.check_neverHalts c1607M c1607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1607t_closed)⟩
noncomputable def c1608M : Machine 4 := unpackMachine4 23078353477
noncomputable def c1608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f7c3203040fd33f7c3c33f3c3000c0c3030f3cfc
noncomputable def c1608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffe30ffc3ff3f83fef0f80fe33f8ffe
noncomputable def c1608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1608tl c1608tr
noncomputable def c1608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1608t⟩
theorem c1608tl_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tl.values = true := by
  decide +kernel
theorem c1608tr_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608tr.values = true := by
  decide +kernel
theorem c1608t_closed : every (GhostNGram.checkLocal c1608M c1608S 1) c1608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1608tl c1608tr (by decide +kernel) c1608tl_closed c1608tr_closed
noncomputable def c1608 : VerifiedNonhalting4 := ⟨c1608M,
  GhostNGram.check_neverHalts c1608M c1608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1608t_closed)⟩
noncomputable def c1609M : Machine 4 := unpackMachine4 23651313497
noncomputable def c1609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f00f80fef00c0c100c0c3030f00fd
noncomputable def c1609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c1609t⟩
theorem c1609t_closed : every (GhostNGram.checkLocal c1609M c1609S 1) c1609t.values = true := by
  decide +kernel
noncomputable def c1609 : VerifiedNonhalting4 := ⟨c1609M,
  GhostNGram.check_neverHalts c1609M c1609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1609t_closed)⟩
noncomputable def c1610M : Machine 4 := unpackMachine4 24291313497
noncomputable def c1610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f80c103f403ef0f0cfc00c0c3030f3cfc
noncomputable def c1610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffffef3f83fe3ffbc33
noncomputable def c1610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1610tl c1610tr
noncomputable def c1610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1610t⟩
theorem c1610tl_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tl.values = true := by
  decide +kernel
theorem c1610tr_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610tr.values = true := by
  decide +kernel
theorem c1610t_closed : every (GhostNGram.checkLocal c1610M c1610S 1) c1610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1610tl c1610tr (by decide +kernel) c1610tl_closed c1610tr_closed
noncomputable def c1610 : VerifiedNonhalting4 := ⟨c1610M,
  GhostNGram.check_neverHalts c1610M c1610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1610t_closed)⟩
noncomputable def c1611M : Machine 4 := unpackMachine4 23075633597
noncomputable def c1611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc03e03f8c3f03040fd00c0c3030f03c2
noncomputable def c1611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1611t⟩
theorem c1611t_closed : every (GhostNGram.checkLocal c1611M c1611S 1) c1611t.values = true := by
  decide +kernel
noncomputable def c1611 : VerifiedNonhalting4 := ⟨c1611M,
  GhostNGram.check_neverHalts c1611M c1611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1611t_closed)⟩
noncomputable def c1612M : Machine 4 := unpackMachine4 23077233597
noncomputable def c1612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffd0fc80fdfff00c133f4cfcf3f0c3c00c0c30f0f0ffc
noncomputable def c1612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3fe03f8cfe3ff80ff
noncomputable def c1612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1612tl c1612tr
noncomputable def c1612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1612t⟩
theorem c1612tl_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tl.values = true := by
  decide +kernel
theorem c1612tr_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612tr.values = true := by
  decide +kernel
theorem c1612t_closed : every (GhostNGram.checkLocal c1612M c1612S 1) c1612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1612tl c1612tr (by decide +kernel) c1612tl_closed c1612tr_closed
noncomputable def c1612 : VerifiedNonhalting4 := ⟨c1612M,
  GhostNGram.check_neverHalts c1612M c1612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1612t_closed)⟩
noncomputable def c1613M : Machine 4 := unpackMachine4 24419313257
noncomputable def c1613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f70c1330403d03330cc00c303030c00c1
noncomputable def c1613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff3f0cc3f03fc3c300fb03e300f3c3
noncomputable def c1613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1613tl c1613tr
noncomputable def c1613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1613t⟩
theorem c1613tl_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tl.values = true := by
  decide +kernel
theorem c1613tr_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613tr.values = true := by
  decide +kernel
theorem c1613t_closed : every (GhostNGram.checkLocal c1613M c1613S 1) c1613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1613tl c1613tr (by decide +kernel) c1613tl_closed c1613tr_closed
noncomputable def c1613 : VerifiedNonhalting4 := ⟨c1613M,
  GhostNGram.check_neverHalts c1613M c1613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1613t_closed)⟩
noncomputable def c1614M : Machine 4 := unpackMachine4 24419313277
noncomputable def c1614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff00f83c330fc0c100c0c3003300fd
noncomputable def c1614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1614t⟩
theorem c1614t_closed : every (GhostNGram.checkLocal c1614M c1614S 1) c1614t.values = true := by
  decide +kernel
noncomputable def c1614 : VerifiedNonhalting4 := ⟨c1614M,
  GhostNGram.check_neverHalts c1614M c1614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1614t_closed)⟩
noncomputable def c1615M : Machine 4 := unpackMachine4 24419313457
noncomputable def c1615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d03f70c13307cc103f30fc00c303030c00c1
noncomputable def c1615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fffc330fc0ff0f0f3c300fb03ef00cfc3
noncomputable def c1615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1615tl c1615tr
noncomputable def c1615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1615t⟩
theorem c1615tl_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tl.values = true := by
  decide +kernel
theorem c1615tr_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615tr.values = true := by
  decide +kernel
theorem c1615t_closed : every (GhostNGram.checkLocal c1615M c1615S 1) c1615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1615tl c1615tr (by decide +kernel) c1615tl_closed c1615tr_closed
noncomputable def c1615 : VerifiedNonhalting4 := ⟨c1615M,
  GhostNGram.check_neverHalts c1615M c1615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1615t_closed)⟩
noncomputable def c1616M : Machine 4 := unpackMachine4 24483313217
noncomputable def c1616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0fd00c0c30030403e
noncomputable def c1616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1616t⟩
theorem c1616t_closed : every (GhostNGram.checkLocal c1616M c1616S 1) c1616t.values = true := by
  decide +kernel
noncomputable def c1616 : VerifiedNonhalting4 := ⟨c1616M,
  GhostNGram.check_neverHalts c1616M c1616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1616t_closed)⟩
noncomputable def c1617M : Machine 4 := unpackMachine4 24739313217
noncomputable def c1617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd3fc00c103f4f3000c0c300cc0cf0
noncomputable def c1617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcf3f0cf83c330fc0ff
noncomputable def c1617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1617tl c1617tr
noncomputable def c1617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1617t⟩
theorem c1617tl_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tl.values = true := by
  decide +kernel
theorem c1617tr_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617tr.values = true := by
  decide +kernel
theorem c1617t_closed : every (GhostNGram.checkLocal c1617M c1617S 1) c1617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1617tl c1617tr (by decide +kernel) c1617tl_closed c1617tr_closed
noncomputable def c1617 : VerifiedNonhalting4 := ⟨c1617M,
  GhostNGram.check_neverHalts c1617M c1617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1617t_closed)⟩
noncomputable def c1618M : Machine 4 := unpackMachine4 24803633217
noncomputable def c1618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3080fd0ff40c100c0c300c0403d
noncomputable def c1618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcc3f00f8c030f0c0ff
noncomputable def c1618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1618tl c1618tr
noncomputable def c1618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1618t⟩
theorem c1618tl_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tl.values = true := by
  decide +kernel
theorem c1618tr_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618tr.values = true := by
  decide +kernel
theorem c1618t_closed : every (GhostNGram.checkLocal c1618M c1618S 1) c1618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1618tl c1618tr (by decide +kernel) c1618tl_closed c1618tr_closed
noncomputable def c1618 : VerifiedNonhalting4 := ⟨c1618M,
  GhostNGram.check_neverHalts c1618M c1618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1618t_closed)⟩
noncomputable def c1619M : Machine 4 := unpackMachine4 24804273217
noncomputable def c1619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff430103040fd3cc0cf000c0c300cc0ff0
noncomputable def c1619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33fc3ff0f0cc3f0f0803e0cf8f3f
noncomputable def c1619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1619tl c1619tr
noncomputable def c1619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1619t⟩
theorem c1619tl_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tl.values = true := by
  decide +kernel
theorem c1619tr_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619tr.values = true := by
  decide +kernel
theorem c1619t_closed : every (GhostNGram.checkLocal c1619M c1619S 1) c1619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1619tl c1619tr (by decide +kernel) c1619tl_closed c1619tr_closed
noncomputable def c1619 : VerifiedNonhalting4 := ⟨c1619M,
  GhostNGram.check_neverHalts c1619M c1619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1619t_closed)⟩
noncomputable def c1620M : Machine 4 := unpackMachine4 24805233217
noncomputable def c1620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8cfd3ff40f20304c3d00c0c300c040fd
noncomputable def c1620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff00c3c330fccff
noncomputable def c1620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1620tl c1620tr
noncomputable def c1620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1620t⟩
theorem c1620tl_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tl.values = true := by
  decide +kernel
theorem c1620tr_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620tr.values = true := by
  decide +kernel
theorem c1620t_closed : every (GhostNGram.checkLocal c1620M c1620S 1) c1620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1620tl c1620tr (by decide +kernel) c1620tl_closed c1620tr_closed
noncomputable def c1620 : VerifiedNonhalting4 := ⟨c1620M,
  GhostNGram.check_neverHalts c1620M c1620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1620t_closed)⟩
noncomputable def c1621M : Machine 4 := unpackMachine4 24868273217
noncomputable def c1621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203040fd0ff4cf000c0c303cc0ff0
noncomputable def c1621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcf3f0cf83c330fc0ff
noncomputable def c1621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1621tl c1621tr
noncomputable def c1621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1621t⟩
theorem c1621tl_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tl.values = true := by
  decide +kernel
theorem c1621tr_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621tr.values = true := by
  decide +kernel
theorem c1621t_closed : every (GhostNGram.checkLocal c1621M c1621S 1) c1621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1621tl c1621tr (by decide +kernel) c1621tl_closed c1621tr_closed
noncomputable def c1621 : VerifiedNonhalting4 := ⟨c1621M,
  GhostNGram.check_neverHalts c1621M c1621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1621t_closed)⟩
noncomputable def c1622M : Machine 4 := unpackMachine4 24870033217
noncomputable def c1622tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33203040fd0ff4cf000c0c303cc0ff0
noncomputable def c1622tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffcf3f0cf83c330fc0ff
noncomputable def c1622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1622tl c1622tr
noncomputable def c1622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1622t⟩
theorem c1622tl_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tl.values = true := by
  decide +kernel
theorem c1622tr_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622tr.values = true := by
  decide +kernel
theorem c1622t_closed : every (GhostNGram.checkLocal c1622M c1622S 1) c1622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1622tl c1622tr (by decide +kernel) c1622tl_closed c1622tr_closed
noncomputable def c1622 : VerifiedNonhalting4 := ⟨c1622M,
  GhostNGram.check_neverHalts c1622M c1622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1622t_closed)⟩
noncomputable def c1623M : Machine 4 := unpackMachine4 25059313257
noncomputable def c1623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33fd33f7cfd03f70c1c0f70fdff33ccc3f33c3000c0c3033300c1
noncomputable def c1623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3fff0ffff330ff3f330cc3f33fcc0ff
noncomputable def c1623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1623tl c1623tr
noncomputable def c1623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1623t⟩
theorem c1623tl_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tl.values = true := by
  decide +kernel
theorem c1623tr_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623tr.values = true := by
  decide +kernel
theorem c1623t_closed : every (GhostNGram.checkLocal c1623M c1623S 1) c1623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1623tl c1623tr (by decide +kernel) c1623tl_closed c1623tr_closed
noncomputable def c1623 : VerifiedNonhalting4 := ⟨c1623M,
  GhostNGram.check_neverHalts c1623M c1623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1623t_closed)⟩
noncomputable def c1624M : Machine 4 := unpackMachine4 25059313277
noncomputable def c1624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f7ccc00c0c3033300c1
noncomputable def c1624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fcff3c0f83f3cfcfff3
noncomputable def c1624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1624tl c1624tr
noncomputable def c1624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1624t⟩
theorem c1624tl_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tl.values = true := by
  decide +kernel
theorem c1624tr_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624tr.values = true := by
  decide +kernel
theorem c1624t_closed : every (GhostNGram.checkLocal c1624M c1624S 1) c1624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1624tl c1624tr (by decide +kernel) c1624tl_closed c1624tr_closed
noncomputable def c1624 : VerifiedNonhalting4 := ⟨c1624M,
  GhostNGram.check_neverHalts c1624M c1624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1624t_closed)⟩
noncomputable def c1625M : Machine 4 := unpackMachine4 25059313457
noncomputable def c1625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdfff7c3d03f4cfd33f0ffc00c0c30f0c00c1
noncomputable def c1625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc3f330fccff
noncomputable def c1625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1625tl c1625tr
noncomputable def c1625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1625t⟩
theorem c1625tl_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tl.values = true := by
  decide +kernel
theorem c1625tr_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625tr.values = true := by
  decide +kernel
theorem c1625t_closed : every (GhostNGram.checkLocal c1625M c1625S 1) c1625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1625tl c1625tr (by decide +kernel) c1625tl_closed c1625tr_closed
noncomputable def c1625 : VerifiedNonhalting4 := ⟨c1625M,
  GhostNGram.check_neverHalts c1625M c1625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1625t_closed)⟩
noncomputable def c1626M : Machine 4 := unpackMachine4 25059313477
noncomputable def c1626tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xde76dab7350003ae2dcdc3e76b8b735379dae2dcd43e76dab7350007800bcc43e76002f311f9d8000180000000006000448000180de76000060379d800bcc4
noncomputable def c1626tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcef316d76d807cd5b5db601f205c76db3bc8171db601f316d76d8002000048e03f200036b80fc80039ed0000000c80400200039a5cef2000e7b73bc8000dae
noncomputable def c1626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996859100) c1626tll c1626tlr
noncomputable def c1626trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcef2002e33c00781716e70000b8b6efc002000b8cf03f2002e33f799800058f000005c5e4c049800058f000116dce0c00055b73837e66000163c00036adb9f
noncomputable def c1626trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7cb6adaefcef2dab6bbf79dd5b56e701f2b8b6bbf3bcae2daefde7716d5b9c003d5b56e7de7605c5b9c003c5b56e73e7716d5b9cf9dd5b56e7
noncomputable def c1626tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1073072248551) c1626trl c1626trr
noncomputable def c1626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3555383270838) c1626tl c1626tr
noncomputable def c1626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x156d62da81716d5ab8b40058000), (unpackWindows 9 3 5 0x6f3b3e779de40fc80f9001e001c0020000), c1626t⟩
theorem c1626tll_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626tll.values = true := by
  decide +kernel
theorem c1626tlr_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626tlr.values = true := by
  decide +kernel
theorem c1626tl_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996859100) c1626tll c1626tlr (by decide +kernel) c1626tll_closed c1626tlr_closed
theorem c1626trl_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626trl.values = true := by
  decide +kernel
theorem c1626trr_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626trr.values = true := by
  decide +kernel
theorem c1626tr_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1073072248551) c1626trl c1626trr (by decide +kernel) c1626trl_closed c1626trr_closed
theorem c1626t_closed : every (GhostNGram.checkLocal c1626M c1626S 2) c1626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3555383270838) c1626tl c1626tr (by decide +kernel) c1626tl_closed c1626tr_closed
noncomputable def c1626 : VerifiedNonhalting4 := ⟨c1626M,
  GhostNGram.check_neverHalts c1626M c1626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1626t_closed)⟩
noncomputable def c1627M : Machine 4 := unpackMachine4 25123313217
noncomputable def c1627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc3f33ff403e03f403030c00c133f4c3f
noncomputable def c1627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1627t⟩
theorem c1627t_closed : every (GhostNGram.checkLocal c1627M c1627S 1) c1627t.values = true := by
  decide +kernel
noncomputable def c1627 : VerifiedNonhalting4 := ⟨c1627M,
  GhostNGram.check_neverHalts c1627M c1627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1627t_closed)⟩
noncomputable def c1628M : Machine 4 := unpackMachine4 25379313257
noncomputable def c1628tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300cc0ffc33ff0003330ff0000c0303003fc0cff0
noncomputable def c1628tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff330fcc33f3333cc0c33330cc0cf300fcc
noncomputable def c1628tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49356) c1628tlll c1628tllr
noncomputable def c1628tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003d0ff073fc1000f70fc10030700c103f04cfc1
noncomputable def c1628tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3ff4c3fd03ff403fd003f700fd303f703fd
noncomputable def c1628tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c1628tlrl c1628tlrr
noncomputable def c1628tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c1628tll c1628tlr
noncomputable def c1628trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33033c3ff8cffe0c0ccc3fe000f803fec0ff80ffe
noncomputable def c1628trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcf0ff333fcf33f3c0fccc3f30cfcc0ff3
noncomputable def c1628trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c1628trll c1628trlr
noncomputable def c1628trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc30ffcc3ff00ff0c0ff303f003fcc0ff
noncomputable def c1628trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfffccfff0fffc0fff30ffc33ffccfff0fff
noncomputable def c1628trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197631) c1628trrl c1628trrr
noncomputable def c1628tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c1628trl c1628trr
noncomputable def c1628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1628tl c1628tr
noncomputable def c1628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0x330ccc00), c1628t⟩
theorem c1628tlll_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tlll.values = true := by
  decide +kernel
theorem c1628tllr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tllr.values = true := by
  decide +kernel
theorem c1628tll_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49356) c1628tlll c1628tllr (by decide +kernel) c1628tlll_closed c1628tllr_closed
theorem c1628tlrl_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tlrl.values = true := by
  decide +kernel
theorem c1628tlrr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tlrr.values = true := by
  decide +kernel
theorem c1628tlr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c1628tlrl c1628tlrr (by decide +kernel) c1628tlrl_closed c1628tlrr_closed
theorem c1628tl_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c1628tll c1628tlr (by decide +kernel) c1628tll_closed c1628tlr_closed
theorem c1628trll_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628trll.values = true := by
  decide +kernel
theorem c1628trlr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628trlr.values = true := by
  decide +kernel
theorem c1628trl_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c1628trll c1628trlr (by decide +kernel) c1628trll_closed c1628trlr_closed
theorem c1628trrl_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628trrl.values = true := by
  decide +kernel
theorem c1628trrr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628trrr.values = true := by
  decide +kernel
theorem c1628trr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197631) c1628trrl c1628trrr (by decide +kernel) c1628trrl_closed c1628trrr_closed
theorem c1628tr_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c1628trl c1628trr (by decide +kernel) c1628trl_closed c1628trr_closed
theorem c1628t_closed : every (GhostNGram.checkLocal c1628M c1628S 2) c1628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1628tl c1628tr (by decide +kernel) c1628tl_closed c1628tr_closed
noncomputable def c1628 : VerifiedNonhalting4 := ⟨c1628M,
  GhostNGram.check_neverHalts c1628M c1628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1628t_closed)⟩
noncomputable def c1629M : Machine 4 := unpackMachine4 25379313457
noncomputable def c1629tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfff3f0fc0cff030fc000c0303003fc0f0fc
noncomputable def c1629tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf8f3fd3fff400fd03f04f03dfc0f4f0fd
noncomputable def c1629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1629tll c1629tlr
noncomputable def c1629tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffffc3fff3fffff3ff0cffcf3ff03ffcf0fffc0fc00ff03fcc0ffefc0cc03f30c0fff0ff
noncomputable def c1629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1629tl c1629tr
noncomputable def c1629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1629t⟩
theorem c1629tll_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629tll.values = true := by
  decide +kernel
theorem c1629tlr_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629tlr.values = true := by
  decide +kernel
theorem c1629tl_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1629tll c1629tlr (by decide +kernel) c1629tll_closed c1629tlr_closed
theorem c1629tr_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629tr.values = true := by
  decide +kernel
theorem c1629t_closed : every (GhostNGram.checkLocal c1629M c1629S 2) c1629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1629tl c1629tr (by decide +kernel) c1629tl_closed c1629tr_closed
noncomputable def c1629 : VerifiedNonhalting4 := ⟨c1629M,
  GhostNGram.check_neverHalts c1629M c1629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1629t_closed)⟩
noncomputable def c1630M : Machine 4 := unpackMachine4 25443313257
noncomputable def c1630tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff8003e00ff80ffd303f4c3fd33ff4c03d003040fc10cf3000300c0c030cc0ff3000fd
noncomputable def c1630tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcfffccfff0ffff33ff30ffc33ff03ffcc0ffcc0fc00ff0ffcc03f30cfcc0ff30c0ff30ff
noncomputable def c1630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c1630tl c1630tr
noncomputable def c1630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1630t⟩
theorem c1630tl_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630tl.values = true := by
  decide +kernel
theorem c1630tr_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630tr.values = true := by
  decide +kernel
theorem c1630t_closed : every (GhostNGram.checkLocal c1630M c1630S 2) c1630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c1630tl c1630tr (by decide +kernel) c1630tl_closed c1630tr_closed
noncomputable def c1630 : VerifiedNonhalting4 := ⟨c1630M,
  GhostNGram.check_neverHalts c1630M c1630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1630t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part117
