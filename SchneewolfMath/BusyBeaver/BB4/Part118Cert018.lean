import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part118
noncomputable def c1502M : Machine 4 := unpackMachine4 10281049397
noncomputable def c1502tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00c0ffc0fff00cfc03cf03f3c0f3f00c3c0ff30003c0fc30000c0f0303ccc0f0f0
noncomputable def c1502tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc043f010c0043fcc3ff303c010cf303ccc3f33030cc3cc30ff0c3c330f3cc
noncomputable def c1502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64524) c1502tll c1502tlr
noncomputable def c1502trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc332030c8cc320fff433fd03ff4c0320f3f43f3d0c3f43c3d00f04303d0ccf403fd
noncomputable def c1502trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c3c3f0f00c3c300f0f03c330f003f8003e030f8c3f2303c8ccf233fc80cfe
noncomputable def c1502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1502trl c1502trr
noncomputable def c1502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1502tl c1502tr
noncomputable def c1502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1502t⟩
theorem c1502tll_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tll.values = true := by
  decide +kernel
theorem c1502tlr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tlr.values = true := by
  decide +kernel
theorem c1502tl_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64524) c1502tll c1502tlr (by decide +kernel) c1502tll_closed c1502tlr_closed
theorem c1502trl_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502trl.values = true := by
  decide +kernel
theorem c1502trr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502trr.values = true := by
  decide +kernel
theorem c1502tr_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1502trl c1502trr (by decide +kernel) c1502trl_closed c1502trr_closed
theorem c1502t_closed : every (GhostNGram.checkLocal c1502M c1502S 2) c1502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1502tl c1502tr (by decide +kernel) c1502tl_closed c1502tr_closed
noncomputable def c1502 : VerifiedNonhalting4 := ⟨c1502M,
  GhostNGram.check_neverHalts c1502M c1502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1502t_closed)⟩
noncomputable def c1503M : Machine 4 := unpackMachine4 23081049397
noncomputable def c1503tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00c0ffc0fff00cfc0fcf000fc0f3f03c3c0ff300c3c0fc30000c0f0303ccc03cf0
noncomputable def c1503tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc10cc043f010c0043fcc3ff303c010cf303ccc3f33030cc3cc30ff0c3c330f3cc
noncomputable def c1503tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64524) c1503tll c1503tlr
noncomputable def c1503trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f230cc8cf32300c80ffd0fff4cc3200ff430fd0f3f4333d0c0f43c3d0fcf433fd
noncomputable def c1503trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f0ccfc0f3f0f0fc0ffe0c0fc033f033f80c3e003f8cff2333c8c3f2000f803fe
noncomputable def c1503tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c1503trl c1503trr
noncomputable def c1503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4033) c1503tl c1503tr
noncomputable def c1503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1503t⟩
theorem c1503tll_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tll.values = true := by
  decide +kernel
theorem c1503tlr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tlr.values = true := by
  decide +kernel
theorem c1503tl_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64524) c1503tll c1503tlr (by decide +kernel) c1503tll_closed c1503tlr_closed
theorem c1503trl_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503trl.values = true := by
  decide +kernel
theorem c1503trr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503trr.values = true := by
  decide +kernel
theorem c1503tr_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c1503trl c1503trr (by decide +kernel) c1503trl_closed c1503trr_closed
theorem c1503t_closed : every (GhostNGram.checkLocal c1503M c1503S 2) c1503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4033) c1503tl c1503tr (by decide +kernel) c1503tl_closed c1503tr_closed
noncomputable def c1503 : VerifiedNonhalting4 := ⟨c1503M,
  GhostNGram.check_neverHalts c1503M c1503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1503t_closed)⟩
noncomputable def c1504M : Machine 4 := unpackMachine4 1321049497
noncomputable def c1504tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c1f3f0c010307cf000c303033c0cfc
noncomputable def c1504tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc0c803ec0f8ffdf3043fdcff7ffd
noncomputable def c1504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c1504tl c1504tr
noncomputable def c1504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1504t⟩
theorem c1504tl_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tl.values = true := by
  decide +kernel
theorem c1504tr_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504tr.values = true := by
  decide +kernel
theorem c1504t_closed : every (GhostNGram.checkLocal c1504M c1504S 1) c1504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c1504tl c1504tr (by decide +kernel) c1504tl_closed c1504tr_closed
noncomputable def c1504 : VerifiedNonhalting4 := ⟨c1504M,
  GhostNGram.check_neverHalts c1504M c1504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1504t_closed)⟩
noncomputable def c1505M : Machine 4 := unpackMachine4 3881049497
noncomputable def c1505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ef03fffd0ff4ffdc0cbcfc3007cf000c0cf033f00c1
noncomputable def c1505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1505t⟩
theorem c1505t_closed : every (GhostNGram.checkLocal c1505M c1505S 1) c1505t.values = true := by
  decide +kernel
noncomputable def c1505 : VerifiedNonhalting4 := ⟨c1505M,
  GhostNGram.check_neverHalts c1505M c1505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1505t_closed)⟩
noncomputable def c1506M : Machine 4 := unpackMachine4 10281049497
noncomputable def c1506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03cc3ef0fb0323ff7ffd00f80c13007c0133f003033c3cf0f3f03fd
noncomputable def c1506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1506t⟩
theorem c1506t_closed : every (GhostNGram.checkLocal c1506M c1506S 1) c1506t.values = true := by
  decide +kernel
noncomputable def c1506 : VerifiedNonhalting4 := ⟨c1506M,
  GhostNGram.check_neverHalts c1506M c1506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1506t_closed)⟩
noncomputable def c1507M : Machine 4 := unpackMachine4 15401049497
noncomputable def c1507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfbc3ffff43fd3ff7032f007cfc3007cf000c0cf033f00c1
noncomputable def c1507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1507t⟩
theorem c1507t_closed : every (GhostNGram.checkLocal c1507M c1507S 1) c1507t.values = true := by
  decide +kernel
noncomputable def c1507 : VerifiedNonhalting4 := ⟨c1507M,
  GhostNGram.check_neverHalts c1507M c1507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1507t_closed)⟩
noncomputable def c1508M : Machine 4 := unpackMachine4 16681049497
noncomputable def c1508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfbc3fc0c8ffdfff7c320307cfc3007cf000c0cf033f03fd
noncomputable def c1508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1508t⟩
theorem c1508t_closed : every (GhostNGram.checkLocal c1508M c1508S 1) c1508t.values = true := by
  decide +kernel
noncomputable def c1508 : VerifiedNonhalting4 := ⟨c1508M,
  GhostNGram.check_neverHalts c1508M c1508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1508t_closed)⟩
noncomputable def c1509M : Machine 4 := unpackMachine4 20521049497
noncomputable def c1509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f0ff703200f8c0100c0cf033f00c1
noncomputable def c1509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1509t⟩
theorem c1509t_closed : every (GhostNGram.checkLocal c1509M c1509S 1) c1509t.values = true := by
  decide +kernel
noncomputable def c1509 : VerifiedNonhalting4 := ⟨c1509M,
  GhostNGram.check_neverHalts c1509M c1509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1509t_closed)⟩
noncomputable def c1510M : Machine 4 := unpackMachine4 23081049597
noncomputable def c1510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3043c13ff3ffc3007c3c33f0cf000c3c300fc3cfc
noncomputable def c1510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff3ffc0fe0ff8cffc0c83f233f43fd3ff403e
noncomputable def c1510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1510tl c1510tr
noncomputable def c1510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1510t⟩
theorem c1510tl_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tl.values = true := by
  decide +kernel
theorem c1510tr_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510tr.values = true := by
  decide +kernel
theorem c1510t_closed : every (GhostNGram.checkLocal c1510M c1510S 1) c1510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1510tl c1510tr (by decide +kernel) c1510tl_closed c1510tr_closed
noncomputable def c1510 : VerifiedNonhalting4 := ⟨c1510M,
  GhostNGram.check_neverHalts c1510M c1510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1510t_closed)⟩
noncomputable def c1511M : Machine 4 := unpackMachine4 1321065297
noncomputable def c1511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3d30040c1c304ccc00c0cf0f3c3ccc
noncomputable def c1511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f00f8cfef3fb032cff4ffdfff7c32
noncomputable def c1511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1511tl c1511tr
noncomputable def c1511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1511t⟩
theorem c1511tl_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tl.values = true := by
  decide +kernel
theorem c1511tr_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511tr.values = true := by
  decide +kernel
theorem c1511t_closed : every (GhostNGram.checkLocal c1511M c1511S 1) c1511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1511tl c1511tr (by decide +kernel) c1511tl_closed c1511tr_closed
noncomputable def c1511 : VerifiedNonhalting4 := ⟨c1511M,
  GhostNGram.check_neverHalts c1511M c1511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1511t_closed)⟩
noncomputable def c1512M : Machine 4 := unpackMachine4 14121065297
noncomputable def c1512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f40fdf0040c1c304cccf330cf000c0c30f3c0c01
noncomputable def c1512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec0fc03e30f8cfefff70320ff73fd3ff7c32
noncomputable def c1512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1512tl c1512tr
noncomputable def c1512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1512t⟩
theorem c1512tl_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tl.values = true := by
  decide +kernel
theorem c1512tr_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512tr.values = true := by
  decide +kernel
theorem c1512t_closed : every (GhostNGram.checkLocal c1512M c1512S 1) c1512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1512tl c1512tr (by decide +kernel) c1512tl_closed c1512tr_closed
noncomputable def c1512 : VerifiedNonhalting4 := ⟨c1512M,
  GhostNGram.check_neverHalts c1512M c1512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1512t_closed)⟩
noncomputable def c1513M : Machine 4 := unpackMachine4 1321065397
noncomputable def c1513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3d3f07fc10f040c1c3073c1f333cf033330f000c00f033c0c01
noncomputable def c1513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0fcc3cf0ff3fb0fe33f830f00fb032f0c8ffd0ff73fdfff40fe
noncomputable def c1513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1513tl c1513tr
noncomputable def c1513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1513t⟩
theorem c1513tl_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tl.values = true := by
  decide +kernel
theorem c1513tr_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513tr.values = true := by
  decide +kernel
theorem c1513t_closed : every (GhostNGram.checkLocal c1513M c1513S 1) c1513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1513tl c1513tr (by decide +kernel) c1513tl_closed c1513tr_closed
noncomputable def c1513 : VerifiedNonhalting4 := ⟨c1513M,
  GhostNGram.check_neverHalts c1513M c1513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1513t_closed)⟩
noncomputable def c1514M : Machine 4 := unpackMachine4 2601065397
noncomputable def c1514tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fdcff40c1c307c3d3333ccc00c0cf0f3c0c01
noncomputable def c1514tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0f00f8cfefff7032f0cbcfe
noncomputable def c1514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1514tl c1514tr
noncomputable def c1514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1514t⟩
theorem c1514tl_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tl.values = true := by
  decide +kernel
theorem c1514tr_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514tr.values = true := by
  decide +kernel
theorem c1514t_closed : every (GhostNGram.checkLocal c1514M c1514S 1) c1514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1514tl c1514tr (by decide +kernel) c1514tl_closed c1514tr_closed
noncomputable def c1514 : VerifiedNonhalting4 := ⟨c1514M,
  GhostNGram.check_neverHalts c1514M c1514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1514t_closed)⟩
noncomputable def c1515M : Machine 4 := unpackMachine4 3881065397
noncomputable def c1515tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01ffc0cccf3303f000c0cf0f3c0ff0
noncomputable def c1515tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff7c3d03043c130f4cfd
noncomputable def c1515tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c1515tll c1515tlr
noncomputable def c1515trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fb3f200fb0f2c0cbc3203c83f2
noncomputable def c1515trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3cffe33fbcfe0ffbffe
noncomputable def c1515tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1515trl c1515trr
noncomputable def c1515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1515tl c1515tr
noncomputable def c1515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1515t⟩
theorem c1515tll_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tll.values = true := by
  decide +kernel
theorem c1515tlr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tlr.values = true := by
  decide +kernel
theorem c1515tl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c1515tll c1515tlr (by decide +kernel) c1515tll_closed c1515tlr_closed
theorem c1515trl_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515trl.values = true := by
  decide +kernel
theorem c1515trr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515trr.values = true := by
  decide +kernel
theorem c1515tr_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1515trl c1515trr (by decide +kernel) c1515trl_closed c1515trr_closed
theorem c1515t_closed : every (GhostNGram.checkLocal c1515M c1515S 1) c1515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1515tl c1515tr (by decide +kernel) c1515tl_closed c1515tr_closed
noncomputable def c1515 : VerifiedNonhalting4 := ⟨c1515M,
  GhostNGram.check_neverHalts c1515M c1515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1515t_closed)⟩
noncomputable def c1516M : Machine 4 := unpackMachine4 10281065397
noncomputable def c1516tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3001fc007f3f03c333f0ccfc3c033f0000c030f03c3c0f3f0
noncomputable def c1516tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fdfcff7f0fd00ff433fd3c0f7f03d3cc07f30100304f0fd
noncomputable def c1516tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13057) c1516tll c1516tlr
noncomputable def c1516trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03e030f8c0f2f03c8003e300cbc0320fff4fffdffff7f032
noncomputable def c1516trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf30ffcc3cf3fefcff8330f3c3fbf0fe3f0fbfc3e0c3f833fe
noncomputable def c1516tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15422) c1516trl c1516trr
noncomputable def c1516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1516tl c1516tr
noncomputable def c1516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xfcf0c0), c1516t⟩
theorem c1516tll_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tll.values = true := by
  decide +kernel
theorem c1516tlr_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tlr.values = true := by
  decide +kernel
theorem c1516tl_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13057) c1516tll c1516tlr (by decide +kernel) c1516tll_closed c1516tlr_closed
theorem c1516trl_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516trl.values = true := by
  decide +kernel
theorem c1516trr_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516trr.values = true := by
  decide +kernel
theorem c1516tr_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15422) c1516trl c1516trr (by decide +kernel) c1516trl_closed c1516trr_closed
theorem c1516t_closed : every (GhostNGram.checkLocal c1516M c1516S 2) c1516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1516tl c1516tr (by decide +kernel) c1516tl_closed c1516tr_closed
noncomputable def c1516 : VerifiedNonhalting4 := ⟨c1516M,
  GhostNGram.check_neverHalts c1516M c1516S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1516t_closed)⟩
noncomputable def c1517M : Machine 4 := unpackMachine4 14121065397
noncomputable def c1517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30040c1f0f4ccc00c0cf0f3c3ccc
noncomputable def c1517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff3f833f3cfc03efff7032f0c8cfe
noncomputable def c1517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1517tl c1517tr
noncomputable def c1517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1517t⟩
theorem c1517tl_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tl.values = true := by
  decide +kernel
theorem c1517tr_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517tr.values = true := by
  decide +kernel
theorem c1517t_closed : every (GhostNGram.checkLocal c1517M c1517S 1) c1517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1517tl c1517tr (by decide +kernel) c1517tl_closed c1517tr_closed
noncomputable def c1517 : VerifiedNonhalting4 := ⟨c1517M,
  GhostNGram.check_neverHalts c1517M c1517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1517t_closed)⟩
noncomputable def c1518M : Machine 4 := unpackMachine4 15401065397
noncomputable def c1518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f43fdc304cc1f307ccc3007cf000c0cf033300c1
noncomputable def c1518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3ff3f833fccfc03ec0fb0323ff7ffdf0c8cfe
noncomputable def c1518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1518tl c1518tr
noncomputable def c1518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1518t⟩
theorem c1518tl_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tl.values = true := by
  decide +kernel
theorem c1518tr_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518tr.values = true := by
  decide +kernel
theorem c1518t_closed : every (GhostNGram.checkLocal c1518M c1518S 1) c1518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1518tl c1518tr (by decide +kernel) c1518tl_closed c1518tr_closed
noncomputable def c1518 : VerifiedNonhalting4 := ⟨c1518M,
  GhostNGram.check_neverHalts c1518M c1518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1518t_closed)⟩
noncomputable def c1519M : Machine 4 := unpackMachine4 21801065397
noncomputable def c1519tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc040c1f007fcc3004f01f333ff03333cf000c0cf03fc0fcc
noncomputable def c1519tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff70fdfcf40fd33f4c3df0f4fc13307cc1ff04f3d
noncomputable def c1519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c1519tll c1519tlr
noncomputable def c1519trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3e00fb3f2ffcb03ec3cb332fccb0323ff7ffdf0cbcf2
noncomputable def c1519trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33f3ffbffeccfccfef3fbf3eccf8f3ec3fb3fe
noncomputable def c1519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1519trl c1519trr
noncomputable def c1519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1519tl c1519tr
noncomputable def c1519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c1519t⟩
theorem c1519tll_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tll.values = true := by
  decide +kernel
theorem c1519tlr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tlr.values = true := by
  decide +kernel
theorem c1519tl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c1519tll c1519tlr (by decide +kernel) c1519tll_closed c1519tlr_closed
theorem c1519trl_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519trl.values = true := by
  decide +kernel
theorem c1519trr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519trr.values = true := by
  decide +kernel
theorem c1519tr_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1519trl c1519trr (by decide +kernel) c1519trl_closed c1519trr_closed
theorem c1519t_closed : every (GhostNGram.checkLocal c1519M c1519S 1) c1519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1519tl c1519tr (by decide +kernel) c1519tl_closed c1519tr_closed
noncomputable def c1519 : VerifiedNonhalting4 := ⟨c1519M,
  GhostNGram.check_neverHalts c1519M c1519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1519t_closed)⟩
noncomputable def c1520M : Machine 4 := unpackMachine4 23081065397
noncomputable def c1520tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x272950073529429f2400074992729b0001d2640045401cd4a52729b0001cf100000000000c0000004a3443000042400073c4047c90001d264
noncomputable def c1520tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x11f240000647400000000c40100002344310040109000004019ca86344d4a5042594a345c9c29b6528d17272729b00000401
noncomputable def c1520tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1243612402324) c1520tlll c1520tllr
noncomputable def c1520tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x966700734a499ca6cd4a3651496670001ca496d99c00072926729b1d28d9459ca6c0000647400040073df250042474a3651401093528d945
noncomputable def c1520tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x1091000001c0801150074a58d9ca5401d2963672a18d17255d2599e344d2925b6678d134a4900486345c957599ca0073df6d
noncomputable def c1520tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 482028482153033) c1520tlrl c1520tlrr
noncomputable def c1520tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 184481730271517) c1520tll c1520tlr
noncomputable def c1520trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1b6671d28d12a6672800006c78000445c5e1262599c74a344a800044a34490e7c96400001c08a6d900000702000100000243800003528d112
noncomputable def c1520trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x66729171785b845650001cd4a2959400073528011f0001c93e6d99cd4a344a999ca0001db366672928d16cda729f0001c93e
noncomputable def c1520trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 165370017665322) c1520trll c1520trlr
noncomputable def c1520trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0xa6d944d4a78e1096473529e38a6d91cd4a78e1096513529e3842590074a78e2a19528d135c800041d28d57e6672874a355f8a6d90074a78e
noncomputable def c1520trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6672913528e1d99ca0074a36f0001113528e1c01098d1717679ca7c01d28c9c00041cd4a3576672873528d5e729b8d171767
noncomputable def c1520trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1232663257895) c1520trrl c1520trrr
noncomputable def c1520tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 79599873838450) c1520trl c1520trr
noncomputable def c1520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183360743802626) c1520tl c1520tr
noncomputable def c1520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 6 0xd4a31d28e345c44d4873520074928d18d13401cd0001c0000), (unpackWindows 17 3 6 0x1b6672599e72a100486729f0047e729b29b6442599ca54011566728a7c911f240109000100000), c1520t⟩
theorem c1520tlll_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tlll.values = true := by
  decide +kernel
theorem c1520tllr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tllr.values = true := by
  decide +kernel
theorem c1520tll_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1243612402324) c1520tlll c1520tllr (by decide +kernel) c1520tlll_closed c1520tllr_closed
theorem c1520tlrl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tlrl.values = true := by
  decide +kernel
theorem c1520tlrr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tlrr.values = true := by
  decide +kernel
theorem c1520tlr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 482028482153033) c1520tlrl c1520tlrr (by decide +kernel) c1520tlrl_closed c1520tlrr_closed
theorem c1520tl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 184481730271517) c1520tll c1520tlr (by decide +kernel) c1520tll_closed c1520tlr_closed
theorem c1520trll_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trll.values = true := by
  decide +kernel
theorem c1520trlr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trlr.values = true := by
  decide +kernel
theorem c1520trl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 165370017665322) c1520trll c1520trlr (by decide +kernel) c1520trll_closed c1520trlr_closed
theorem c1520trrl_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trrl.values = true := by
  decide +kernel
theorem c1520trrr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trrr.values = true := by
  decide +kernel
theorem c1520trr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1232663257895) c1520trrl c1520trrr (by decide +kernel) c1520trrl_closed c1520trrr_closed
theorem c1520tr_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 79599873838450) c1520trl c1520trr (by decide +kernel) c1520trl_closed c1520trr_closed
theorem c1520t_closed : every (GhostNGram.checkLocal c1520M c1520S 2) c1520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183360743802626) c1520tl c1520tr (by decide +kernel) c1520tl_closed c1520tr_closed
noncomputable def c1520 : VerifiedNonhalting4 := ⟨c1520M,
  GhostNGram.check_neverHalts c1520M c1520S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1520t_closed)⟩
noncomputable def c1521M : Machine 4 := unpackMachine4 1321065497
noncomputable def c1521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc1f304c0103070c1f3c0cfc00c303033c3cfc
noncomputable def c1521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef03c03ec0f8cfefff70320ff73fd3ff7c32
noncomputable def c1521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1521tl c1521tr
noncomputable def c1521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1521t⟩
theorem c1521tl_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tl.values = true := by
  decide +kernel
theorem c1521tr_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521tr.values = true := by
  decide +kernel
theorem c1521t_closed : every (GhostNGram.checkLocal c1521M c1521S 1) c1521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1521tl c1521tr (by decide +kernel) c1521tl_closed c1521tr_closed
noncomputable def c1521 : VerifiedNonhalting4 := ⟨c1521M,
  GhostNGram.check_neverHalts c1521M c1521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1521t_closed)⟩
noncomputable def c1522M : Machine 4 := unpackMachine4 14121065497
noncomputable def c1522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f4c01f0040c1f3c0cfc00c3c3033c3cfc
noncomputable def c1522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3e33fbcfec0cbc320ff4ffdfff403e
noncomputable def c1522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1522tl c1522tr
noncomputable def c1522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1522t⟩
theorem c1522tl_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tl.values = true := by
  decide +kernel
theorem c1522tr_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522tr.values = true := by
  decide +kernel
theorem c1522t_closed : every (GhostNGram.checkLocal c1522M c1522S 1) c1522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1522tl c1522tr (by decide +kernel) c1522tl_closed c1522tr_closed
noncomputable def c1522 : VerifiedNonhalting4 := ⟨c1522M,
  GhostNGram.check_neverHalts c1522M c1522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1522t_closed)⟩
noncomputable def c1523M : Machine 4 := unpackMachine4 2601065597
noncomputable def c1523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd0ff7c3d03070c103f7cfc3007cf000c0cf033f3c01
noncomputable def c1523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff3f83cfcf3c03e30fb0323ff7ffdf0c8cfe
noncomputable def c1523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1523tl c1523tr
noncomputable def c1523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1523t⟩
theorem c1523tl_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tl.values = true := by
  decide +kernel
theorem c1523tr_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523tr.values = true := by
  decide +kernel
theorem c1523t_closed : every (GhostNGram.checkLocal c1523M c1523S 1) c1523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1523tl c1523tr (by decide +kernel) c1523tl_closed c1523tr_closed
noncomputable def c1523 : VerifiedNonhalting4 := ⟨c1523M,
  GhostNGram.check_neverHalts c1523M c1523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1523t_closed)⟩
noncomputable def c1524M : Machine 4 := unpackMachine4 3881065597
noncomputable def c1524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff73fdc304c3df0f7cfc3007cf000c0cf033f00c1
noncomputable def c1524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff3f83cfcf3c0fec3fbc32fff703200f8cfe
noncomputable def c1524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1524tl c1524tr
noncomputable def c1524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1524t⟩
theorem c1524tl_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tl.values = true := by
  decide +kernel
theorem c1524tr_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524tr.values = true := by
  decide +kernel
theorem c1524t_closed : every (GhostNGram.checkLocal c1524M c1524S 1) c1524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1524tl c1524tr (by decide +kernel) c1524tl_closed c1524tr_closed
noncomputable def c1524 : VerifiedNonhalting4 := ⟨c1524M,
  GhostNGram.check_neverHalts c1524M c1524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1524t_closed)⟩
noncomputable def c1525M : Machine 4 := unpackMachine4 14121065597
noncomputable def c1525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30040c1f0f4cfc00c0cf0f3c3cfc
noncomputable def c1525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3f83ff3ffc03efff7032f0c8cfe
noncomputable def c1525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1525tl c1525tr
noncomputable def c1525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1525t⟩
theorem c1525tl_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tl.values = true := by
  decide +kernel
theorem c1525tr_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525tr.values = true := by
  decide +kernel
theorem c1525t_closed : every (GhostNGram.checkLocal c1525M c1525S 1) c1525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1525tl c1525tr (by decide +kernel) c1525tl_closed c1525tr_closed
noncomputable def c1525 : VerifiedNonhalting4 := ⟨c1525M,
  GhostNGram.check_neverHalts c1525M c1525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1525t_closed)⟩
noncomputable def c1526M : Machine 4 := unpackMachine4 15401065597
noncomputable def c1526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7c010307c3d33f3cfc00c0cf0f3c0c01
noncomputable def c1526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfef3f83fff0c803e3ff7ffdc0cbc3e
noncomputable def c1526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1526tl c1526tr
noncomputable def c1526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1526t⟩
theorem c1526tl_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tl.values = true := by
  decide +kernel
theorem c1526tr_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526tr.values = true := by
  decide +kernel
theorem c1526t_closed : every (GhostNGram.checkLocal c1526M c1526S 1) c1526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1526tl c1526tr (by decide +kernel) c1526tl_closed c1526tr_closed
noncomputable def c1526 : VerifiedNonhalting4 := ⟨c1526M,
  GhostNGram.check_neverHalts c1526M c1526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1526t_closed)⟩
noncomputable def c1527M : Machine 4 := unpackMachine4 16681065597
noncomputable def c1527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30040c1f0f4cfc00c0cf0f3c3cfc
noncomputable def c1527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3f83ff3ffc03efff7032f0c8cfe
noncomputable def c1527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1527tl c1527tr
noncomputable def c1527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1527t⟩
theorem c1527tl_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tl.values = true := by
  decide +kernel
theorem c1527tr_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527tr.values = true := by
  decide +kernel
theorem c1527t_closed : every (GhostNGram.checkLocal c1527M c1527S 1) c1527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1527tl c1527tr (by decide +kernel) c1527tl_closed c1527tr_closed
noncomputable def c1527 : VerifiedNonhalting4 := ⟨c1527M,
  GhostNGram.check_neverHalts c1527M c1527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1527t_closed)⟩
noncomputable def c1528M : Machine 4 := unpackMachine4 21801065597
noncomputable def c1528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fdf0f43c130f4cfdf007cfc3007cf000c0cf033f00c1
noncomputable def c1528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffffff83fe3ff83ff33fbc3e03fbc32fff703200fbcfe
noncomputable def c1528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1528tl c1528tr
noncomputable def c1528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1528t⟩
theorem c1528tl_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tl.values = true := by
  decide +kernel
theorem c1528tr_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528tr.values = true := by
  decide +kernel
theorem c1528t_closed : every (GhostNGram.checkLocal c1528M c1528S 1) c1528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1528tl c1528tr (by decide +kernel) c1528tl_closed c1528tr_closed
noncomputable def c1528 : VerifiedNonhalting4 := ⟨c1528M,
  GhostNGram.check_neverHalts c1528M c1528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1528t_closed)⟩
noncomputable def c1529M : Machine 4 := unpackMachine4 23081065597
noncomputable def c1529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfd30f40c10f07c3d3004cfcf3f3cf000c0cf00fc3c01
noncomputable def c1529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff3ffbcfe0ffbffe03f803ef0fbc32fff70320fc8cfe
noncomputable def c1529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1529tl c1529tr
noncomputable def c1529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1529t⟩
theorem c1529tl_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tl.values = true := by
  decide +kernel
theorem c1529tr_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529tr.values = true := by
  decide +kernel
theorem c1529t_closed : every (GhostNGram.checkLocal c1529M c1529S 1) c1529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1529tl c1529tr (by decide +kernel) c1529tl_closed c1529tr_closed
noncomputable def c1529 : VerifiedNonhalting4 := ⟨c1529M,
  GhostNGram.check_neverHalts c1529M c1529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1529t_closed)⟩
noncomputable def c1530M : Machine 4 := unpackMachine4 1321073237
noncomputable def c1530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e333c3fdcff703230040c100c0cf0c0330c1
noncomputable def c1530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1530t⟩
theorem c1530t_closed : every (GhostNGram.checkLocal c1530M c1530S 1) c1530t.values = true := by
  decide +kernel
noncomputable def c1530 : VerifiedNonhalting4 := ⟨c1530M,
  GhostNGram.check_neverHalts c1530M c1530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1530t_closed)⟩
noncomputable def c1531M : Machine 4 := unpackMachine4 1321073337
noncomputable def c1531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c304cf000c303030c300c
noncomputable def c1531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f03e303f032c3f43fdcff403e
noncomputable def c1531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1531tl c1531tr
noncomputable def c1531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1531t⟩
theorem c1531tl_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tl.values = true := by
  decide +kernel
theorem c1531tr_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531tr.values = true := by
  decide +kernel
theorem c1531t_closed : every (GhostNGram.checkLocal c1531M c1531S 1) c1531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1531tl c1531tr (by decide +kernel) c1531tl_closed c1531tr_closed
noncomputable def c1531 : VerifiedNonhalting4 := ⟨c1531M,
  GhostNGram.check_neverHalts c1531M c1531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1531t_closed)⟩
noncomputable def c1532M : Machine 4 := unpackMachine4 1321073357
noncomputable def c1532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff703200f8c0100c0cf0c0300c1
noncomputable def c1532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1532t⟩
theorem c1532t_closed : every (GhostNGram.checkLocal c1532M c1532S 1) c1532t.values = true := by
  decide +kernel
noncomputable def c1532 : VerifiedNonhalting4 := ⟨c1532M,
  GhostNGram.check_neverHalts c1532M c1532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1532t_closed)⟩
noncomputable def c1533M : Machine 4 := unpackMachine4 1321073437
noncomputable def c1533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c304cf000c303030c303c
noncomputable def c1533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f03e303f032c3f43fdcff403e
noncomputable def c1533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1533tl c1533tr
noncomputable def c1533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1533t⟩
theorem c1533tl_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tl.values = true := by
  decide +kernel
theorem c1533tr_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533tr.values = true := by
  decide +kernel
theorem c1533t_closed : every (GhostNGram.checkLocal c1533M c1533S 1) c1533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1533tl c1533tr (by decide +kernel) c1533tl_closed c1533tr_closed
noncomputable def c1533 : VerifiedNonhalting4 := ⟨c1533M,
  GhostNGram.check_neverHalts c1533M c1533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1533t_closed)⟩
noncomputable def c1534M : Machine 4 := unpackMachine4 1321073457
noncomputable def c1534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e333c3fdcff703230040c100c0cf0c0f30c1
noncomputable def c1534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1534t⟩
theorem c1534t_closed : every (GhostNGram.checkLocal c1534M c1534S 1) c1534t.values = true := by
  decide +kernel
noncomputable def c1534 : VerifiedNonhalting4 := ⟨c1534M,
  GhostNGram.check_neverHalts c1534M c1534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1534t_closed)⟩
noncomputable def c1535M : Machine 4 := unpackMachine4 1321073477
noncomputable def c1535tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304c01f0040c1c0f00fc00c0cf0f3c30fc
noncomputable def c1535tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf00f8c3e333f032cff4ffdfff4c32
noncomputable def c1535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1535tl c1535tr
noncomputable def c1535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1535t⟩
theorem c1535tl_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tl.values = true := by
  decide +kernel
theorem c1535tr_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535tr.values = true := by
  decide +kernel
theorem c1535t_closed : every (GhostNGram.checkLocal c1535M c1535S 1) c1535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1535tl c1535tr (by decide +kernel) c1535tl_closed c1535tr_closed
noncomputable def c1535 : VerifiedNonhalting4 := ⟨c1535M,
  GhostNGram.check_neverHalts c1535M c1535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1535t_closed)⟩
noncomputable def c1536M : Machine 4 := unpackMachine4 1321073537
noncomputable def c1536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff703200f8c0100c0cf0c0f00c1
noncomputable def c1536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1536t⟩
theorem c1536t_closed : every (GhostNGram.checkLocal c1536M c1536S 1) c1536t.values = true := by
  decide +kernel
noncomputable def c1536 : VerifiedNonhalting4 := ⟨c1536M,
  GhostNGram.check_neverHalts c1536M c1536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1536t_closed)⟩
noncomputable def c1537M : Machine 4 := unpackMachine4 1321073557
noncomputable def c1537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303e333f0320ff73fd00f80c1c30703c00c0cf03004cc1
noncomputable def c1537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1537t⟩
theorem c1537t_closed : every (GhostNGram.checkLocal c1537M c1537S 1) c1537t.values = true := by
  decide +kernel
noncomputable def c1537 : VerifiedNonhalting4 := ⟨c1537M,
  GhostNGram.check_neverHalts c1537M c1537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1537t_closed)⟩
noncomputable def c1538M : Machine 4 := unpackMachine4 1321073577
noncomputable def c1538tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3fc0cff3c03cf03f003fccc3c00ff0000c3c0300c3c0c03c
noncomputable def c1538tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff4f0c103f0430fd0c0073001f3ff03ffccfff000c1
noncomputable def c1538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c1538tll c1538tlr
noncomputable def c1538trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff23ffcb30f23c3c8f3f2cfff4c0320cff733fd0fff430f2
noncomputable def c1538trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3f30cf3c33cf3cff3ff8f00ff00f803fe03ff830cf
noncomputable def c1538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1538trl c1538trr
noncomputable def c1538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c1538tl c1538tr
noncomputable def c1538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3f00), c1538t⟩
theorem c1538tll_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tll.values = true := by
  decide +kernel
theorem c1538tlr_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tlr.values = true := by
  decide +kernel
theorem c1538tl_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c1538tll c1538tlr (by decide +kernel) c1538tll_closed c1538tlr_closed
theorem c1538trl_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538trl.values = true := by
  decide +kernel
theorem c1538trr_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538trr.values = true := by
  decide +kernel
theorem c1538tr_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1538trl c1538trr (by decide +kernel) c1538trl_closed c1538trr_closed
theorem c1538t_closed : every (GhostNGram.checkLocal c1538M c1538S 2) c1538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c1538tl c1538tr (by decide +kernel) c1538tl_closed c1538tr_closed
noncomputable def c1538 : VerifiedNonhalting4 := ⟨c1538M,
  GhostNGram.check_neverHalts c1538M c1538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1538t_closed)⟩
noncomputable def c1539M : Machine 4 := unpackMachine4 2665073217
noncomputable def c1539t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccfc0f8c03c0c83fdcff403e33040c1c304cf000c3030300703d
noncomputable def c1539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1539t⟩
theorem c1539t_closed : every (GhostNGram.checkLocal c1539M c1539S 1) c1539t.values = true := by
  decide +kernel
noncomputable def c1539 : VerifiedNonhalting4 := ⟨c1539M,
  GhostNGram.check_neverHalts c1539M c1539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1539t_closed)⟩
noncomputable def c1540M : Machine 4 := unpackMachine4 3305073217
noncomputable def c1540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f7fc1c0f73c1c3043c13f04c01f3c3001c3c0030f0c00f033c00c1
noncomputable def c1540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf30cc0fec3fbc33c0cbffd00cb3fdf3f43fd3ff403e
noncomputable def c1540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1540tl c1540tr
noncomputable def c1540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1540t⟩
theorem c1540tl_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tl.values = true := by
  decide +kernel
theorem c1540tr_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540tr.values = true := by
  decide +kernel
theorem c1540t_closed : every (GhostNGram.checkLocal c1540M c1540S 1) c1540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1540tl c1540tr (by decide +kernel) c1540tl_closed c1540tr_closed
noncomputable def c1540 : VerifiedNonhalting4 := ⟨c1540M,
  GhostNGram.check_neverHalts c1540M c1540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1540t_closed)⟩
noncomputable def c1541M : Machine 4 := unpackMachine4 3881073217
noncomputable def c1541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e333f3fdc0c803e03070c100c0cf030043fd
noncomputable def c1541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1541t⟩
theorem c1541t_closed : every (GhostNGram.checkLocal c1541M c1541S 1) c1541t.values = true := by
  decide +kernel
noncomputable def c1541 : VerifiedNonhalting4 := ⟨c1541M,
  GhostNGram.check_neverHalts c1541M c1541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1541t_closed)⟩
noncomputable def c1542M : Machine 4 := unpackMachine4 5225073217
noncomputable def c1542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc03cccfc0c803e000f0c10ff4c0100c0cf003073fd
noncomputable def c1542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1542t⟩
theorem c1542t_closed : every (GhostNGram.checkLocal c1542M c1542S 1) c1542t.values = true := by
  decide +kernel
noncomputable def c1542 : VerifiedNonhalting4 := ⟨c1542M,
  GhostNGram.check_neverHalts c1542M c1542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1542t_closed)⟩
noncomputable def c1543M : Machine 4 := unpackMachine4 5545073217
noncomputable def c1543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf000f00f00fb3fdc0cb03e33040c1c304cf000c303030043fd
noncomputable def c1543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1543t⟩
theorem c1543t_closed : every (GhostNGram.checkLocal c1543M c1543S 1) c1543t.values = true := by
  decide +kernel
noncomputable def c1543 : VerifiedNonhalting4 := ⟨c1543M,
  GhostNGram.check_neverHalts c1543M c1543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1543t_closed)⟩
noncomputable def c1544M : Machine 4 := unpackMachine4 5673073217
noncomputable def c1544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fdff04c3dcf070c10f04fc1f007cf030070f000c00f033c00c1
noncomputable def c1544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff00f0fe000f00ff0f803e30f80323ff7ffdc0c80fe
noncomputable def c1544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1544tl c1544tr
noncomputable def c1544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1544t⟩
theorem c1544tl_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tl.values = true := by
  decide +kernel
theorem c1544tr_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544tr.values = true := by
  decide +kernel
theorem c1544t_closed : every (GhostNGram.checkLocal c1544M c1544S 1) c1544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1544tl c1544tr (by decide +kernel) c1544tl_closed c1544tr_closed
noncomputable def c1544 : VerifiedNonhalting4 := ⟨c1544M,
  GhostNGram.check_neverHalts c1544M c1544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1544t_closed)⟩
noncomputable def c1545M : Machine 4 := unpackMachine4 5865073217
noncomputable def c1545tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70c103f4c0100c0c3033c00c1
noncomputable def c1545tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333f00f303c033cff703200fb033
noncomputable def c1545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1545tl c1545tr
noncomputable def c1545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1545t⟩
theorem c1545tl_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tl.values = true := by
  decide +kernel
theorem c1545tr_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545tr.values = true := by
  decide +kernel
theorem c1545t_closed : every (GhostNGram.checkLocal c1545M c1545S 1) c1545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1545tl c1545tr (by decide +kernel) c1545tl_closed c1545tr_closed
noncomputable def c1545 : VerifiedNonhalting4 := ⟨c1545M,
  GhostNGram.check_neverHalts c1545M c1545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1545t_closed)⟩
noncomputable def c1546M : Machine 4 := unpackMachine4 7721073257
noncomputable def c1546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff703200f8c0100c0cf00c300c1
noncomputable def c1546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1546t⟩
theorem c1546t_closed : every (GhostNGram.checkLocal c1546M c1546S 1) c1546t.values = true := by
  decide +kernel
noncomputable def c1546 : VerifiedNonhalting4 := ⟨c1546M,
  GhostNGram.check_neverHalts c1546M c1546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1546t_closed)⟩
noncomputable def c1547M : Machine 4 := unpackMachine4 7721073277
noncomputable def c1547t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc33c03fe3c03c00f200ff4c032000f80fc10c00400c10c03000300c3c003f000c3030fd
noncomputable def c1547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1547t⟩
theorem c1547t_closed : every (GhostNGram.checkLocal c1547M c1547S 2) c1547t.values = true := by
  decide +kernel
noncomputable def c1547 : VerifiedNonhalting4 := ⟨c1547M,
  GhostNGram.check_neverHalts c1547M c1547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1547t_closed)⟩
noncomputable def c1548M : Machine 4 := unpackMachine4 7721073337
noncomputable def c1548tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30403fd0cc0430010f0043f0100c3033f00ffc030f0000c00c300f3c00f0c
noncomputable def c1548tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0c33c003e030f83ccf30fc8c0f2333c8c332300c8cc3233cc8cff2
noncomputable def c1548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1548tl c1548tr
noncomputable def c1548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1548t⟩
theorem c1548tl_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tl.values = true := by
  decide +kernel
theorem c1548tr_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548tr.values = true := by
  decide +kernel
theorem c1548t_closed : every (GhostNGram.checkLocal c1548M c1548S 2) c1548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1548tl c1548tr (by decide +kernel) c1548tl_closed c1548tr_closed
noncomputable def c1548 : VerifiedNonhalting4 := ⟨c1548M,
  GhostNGram.check_neverHalts c1548M c1548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1548t_closed)⟩
noncomputable def c1549M : Machine 4 := unpackMachine4 7721073437
noncomputable def c1549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0ff703200f8c0100c0cf00cf00c1
noncomputable def c1549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1549t⟩
theorem c1549t_closed : every (GhostNGram.checkLocal c1549M c1549S 1) c1549t.values = true := by
  decide +kernel
noncomputable def c1549 : VerifiedNonhalting4 := ⟨c1549M,
  GhostNGram.check_neverHalts c1549M c1549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1549t_closed)⟩
noncomputable def c1550M : Machine 4 := unpackMachine4 7721073457
noncomputable def c1550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8ccfc0c83fdcff403ec304c01030433c00c0cf0ccf0cc1
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1550t⟩
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 1) c1550t.values = true := by
  decide +kernel
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 7721073557
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330c10330730010030430c100cf0c33c000c030f0cc3c03001
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc33c033e30cf830cf300c8003ecf30403fd30ff4c03e
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 9833073217
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3d030433d3cf4c0100c0cf0f3c3c01
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf33cfcf3333c03e3ff7ffdc0cbc3e
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 1) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 10281073217
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf8ccfc0fb03200f833e0ff70c13304c0100c0cf003073fd
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 1) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 11625073217
noncomputable def c1554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc1cf30730c10030430c10330730f00c004c330000c003300c3c33001
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30cfcc33c030f0f00f3c0330c3c033e30cf8003e30ff4c032300f80c03
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1554t⟩
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tl.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 11945073217
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c8cc3200ff43f01003040ffd0f0043ff00c0043cf0000c030f00cfc03301
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf0c33c030f03c3c3ccf030f8cff2000f8ccf233cc8c0f230fc80c03
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 12073073217
noncomputable def c1556tllll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f00f3c33cf03f3c330f0000c000f00c3c0f0f0
noncomputable def c1556tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00730013c004fff03cfc03ff0cffc03001
noncomputable def c1556tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1556tllll c1556tlllr
noncomputable def c1556tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c1cfc04ff0100304f3013f0043301ccc043f01
noncomputable def c1556tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0f73fc13ff0733c1cf304fcc100f04f3c1
noncomputable def c1556tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61633) c1556tllrl c1556tllrr
noncomputable def c1556tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211969) c1556tlll c1556tllr
noncomputable def c1556tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fdcfcf730fdcf3f7333d0f0f73c3d0ccf43f3d
noncomputable def c1556tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfff7cffd0fff40ffdf0ff433fdccff4cffd
noncomputable def c1556tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1556tlrll c1556tlrlr
noncomputable def c1556tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0f2f0cc8cf32f3ccbcc32300cbc032330c8c332
noncomputable def c1556tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fbcff2000fbc3f2333cbccf230fc8cff2
noncomputable def c1556tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246002) c1556tlrrl c1556tlrrr
noncomputable def c1556tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c1556tlrl c1556tlrr
noncomputable def c1556tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c1556tll c1556tlr
noncomputable def c1556trlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c33e0f0fb3c3e30cf8cc3e0c0fb303e030fbcc3e
noncomputable def c1556trllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf03f800fe303f83f3ecccf8cf3ef3cfb3f3e
noncomputable def c1556trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13118) c1556trlll c1556trllr
noncomputable def c1556trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33003f3ff800030c00fc3fe333fbccfe30ff8cffe
noncomputable def c1556trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f30cff033c30cfc030300c3c03cf00cf303
noncomputable def c1556trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61443) c1556trlrl c1556trlrr
noncomputable def c1556trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3326) c1556trll c1556trlr
noncomputable def c1556trrll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0fcc03cf00f0303fc00f3ff0c000f3003c300f
noncomputable def c1556trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3fc30f0cc3c030f0f03f3c0f3f03cc30f
noncomputable def c1556trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248847) c1556trrll c1556trrlr
noncomputable def c1556trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cf3fc3c30cfcc33c3f0f03c3ccf0ff3c3f3f0f
noncomputable def c1556trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3c3fcfcff3f33cfcf33cfccf0cf3cf3cf
noncomputable def c1556trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15567) c1556trrrl c1556trrrr
noncomputable def c1556trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62223) c1556trrl c1556trrr
noncomputable def c1556tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62403) c1556trl c1556trr
noncomputable def c1556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245822) c1556tl c1556tr
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 6 3 2 0x3f30fc300), c1556t⟩
theorem c1556tllll_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tllll.values = true := by
  decide +kernel
theorem c1556tlllr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlllr.values = true := by
  decide +kernel
theorem c1556tlll_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1556tllll c1556tlllr (by decide +kernel) c1556tllll_closed c1556tlllr_closed
theorem c1556tllrl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tllrl.values = true := by
  decide +kernel
theorem c1556tllrr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tllrr.values = true := by
  decide +kernel
theorem c1556tllr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61633) c1556tllrl c1556tllrr (by decide +kernel) c1556tllrl_closed c1556tllrr_closed
theorem c1556tll_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211969) c1556tlll c1556tllr (by decide +kernel) c1556tlll_closed c1556tllr_closed
theorem c1556tlrll_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlrll.values = true := by
  decide +kernel
theorem c1556tlrlr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlrlr.values = true := by
  decide +kernel
theorem c1556tlrl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1556tlrll c1556tlrlr (by decide +kernel) c1556tlrll_closed c1556tlrlr_closed
theorem c1556tlrrl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlrrl.values = true := by
  decide +kernel
theorem c1556tlrrr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlrrr.values = true := by
  decide +kernel
theorem c1556tlrr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246002) c1556tlrrl c1556tlrrr (by decide +kernel) c1556tlrrl_closed c1556tlrrr_closed
theorem c1556tlr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c1556tlrl c1556tlrr (by decide +kernel) c1556tlrl_closed c1556tlrr_closed
theorem c1556tl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c1556tll c1556tlr (by decide +kernel) c1556tll_closed c1556tlr_closed
theorem c1556trlll_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trlll.values = true := by
  decide +kernel
theorem c1556trllr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trllr.values = true := by
  decide +kernel
theorem c1556trll_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13118) c1556trlll c1556trllr (by decide +kernel) c1556trlll_closed c1556trllr_closed
theorem c1556trlrl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trlrl.values = true := by
  decide +kernel
theorem c1556trlrr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trlrr.values = true := by
  decide +kernel
theorem c1556trlr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61443) c1556trlrl c1556trlrr (by decide +kernel) c1556trlrl_closed c1556trlrr_closed
theorem c1556trl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3326) c1556trll c1556trlr (by decide +kernel) c1556trll_closed c1556trlr_closed
theorem c1556trrll_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trrll.values = true := by
  decide +kernel
theorem c1556trrlr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trrlr.values = true := by
  decide +kernel
theorem c1556trrl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248847) c1556trrll c1556trrlr (by decide +kernel) c1556trrll_closed c1556trrlr_closed
theorem c1556trrrl_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trrrl.values = true := by
  decide +kernel
theorem c1556trrrr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trrrr.values = true := by
  decide +kernel
theorem c1556trrr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15567) c1556trrrl c1556trrrr (by decide +kernel) c1556trrrl_closed c1556trrrr_closed
theorem c1556trr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62223) c1556trrl c1556trrr (by decide +kernel) c1556trrl_closed c1556trrr_closed
theorem c1556tr_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62403) c1556trl c1556trr (by decide +kernel) c1556trl_closed c1556trr_closed
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245822) c1556tl c1556tr (by decide +kernel) c1556tl_closed c1556tr_closed
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 12265073217
noncomputable def c1557tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0043cf00cfc03ff00ccc03f30000c030300f0c030f0
noncomputable def c1557tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc80ffd300c8cc32003f40cfd0cc043f010030403fd
noncomputable def c1557tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15361) c1557tll c1557tlr
noncomputable def c1557trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03c0033030cc000f33fc8003e303c8ccf230fc80c3e
noncomputable def c1557trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf0c33c3ccf0cf3c0f0f0f03c030f0cc3c3f0f
noncomputable def c1557tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3087) c1557trl c1557trr
noncomputable def c1557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c1557tl c1557tr
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1557t⟩
theorem c1557tll_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tll.values = true := by
  decide +kernel
theorem c1557tlr_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tlr.values = true := by
  decide +kernel
theorem c1557tl_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15361) c1557tll c1557tlr (by decide +kernel) c1557tll_closed c1557tlr_closed
theorem c1557trl_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557trl.values = true := by
  decide +kernel
theorem c1557trr_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557trr.values = true := by
  decide +kernel
theorem c1557tr_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3087) c1557trl c1557trr (by decide +kernel) c1557trl_closed c1557trr_closed
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c1557tl c1557tr (by decide +kernel) c1557tl_closed c1557tr_closed
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 12713073217
noncomputable def c1558tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc10c3f43f010f00433010030433f00ffc03cf0000c030f000fc03001
noncomputable def c1558tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c8c3f233cc800f2303c8c032330c80ffd00ff433fd0fff4c332
noncomputable def c1558tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c1558tll c1558tlr
noncomputable def c1558trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc0f00c3c0c0f0c03cf00f0f03c0033030cc03fe000f80c3e03ff8000f
noncomputable def c1558trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3cffcf3f33c33cf3cf3c30cf3c33c3f0f3cc3c0f0f3fc3c3ccf
noncomputable def c1558tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13071) c1558trl c1558trr
noncomputable def c1558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53234) c1558tl c1558tr
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c1558t⟩
theorem c1558tll_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tll.values = true := by
  decide +kernel
theorem c1558tlr_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tlr.values = true := by
  decide +kernel
theorem c1558tl_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c1558tll c1558tlr (by decide +kernel) c1558tll_closed c1558tlr_closed
theorem c1558trl_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558trl.values = true := by
  decide +kernel
theorem c1558trr_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558trr.values = true := by
  decide +kernel
theorem c1558tr_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13071) c1558trl c1558trr (by decide +kernel) c1558trl_closed c1558trr_closed
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53234) c1558tl c1558tr (by decide +kernel) c1558tl_closed c1558tr_closed
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 14121073237
noncomputable def c1559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c307cf000c303033c3c0c
noncomputable def c1559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff00fb03e33ffffd0ff73fd3ff7032
noncomputable def c1559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c1559tl c1559tr
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1559t⟩
theorem c1559tl_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tl.values = true := by
  decide +kernel
theorem c1559tr_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559tr.values = true := by
  decide +kernel
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c1559tl c1559tr (by decide +kernel) c1559tl_closed c1559tr_closed
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 14121073277
noncomputable def c1560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ff0323ff7ffd00f8c010307cf000c0cf0f0303fd
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1560t⟩
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  decide +kernel
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 14121073337
noncomputable def c1561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e33fc0c10ff70323033c0c00c0cf00030c01
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1561t⟩
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  decide +kernel
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 14121073377
noncomputable def c1562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3e33fc03efff703230f83fdf0040c1f03003033c3cf03004ffd
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1562t⟩
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 1) c1562t.values = true := by
  decide +kernel
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 14121073397
noncomputable def c1563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30040c133f7cf000c3c3033c3c0c
noncomputable def c1563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fc03e3ff7ffdc0c8c3f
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
noncomputable def c1564M : Machine 4 := unpackMachine4 14121073437
noncomputable def c1564tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c010307cf000c3c3033c3c3c
noncomputable def c1564tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ff0320ff4ffdfff403e
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1564t⟩
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  decide +kernel
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 14121073457
noncomputable def c1565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcffc0c8ffdfff403e0304c01f007cf000c0cf0f0f03fd
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1565t⟩
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 1) c1565t.values = true := by
  decide +kernel
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
noncomputable def c1566M : Machine 4 := unpackMachine4 14121073477
noncomputable def c1566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1f3f0c01f007c3c00c0cf0f3c0cfc
noncomputable def c1566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3e33ffc323ff7ffdc0c803e
noncomputable def c1566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1566tl c1566tr
noncomputable def c1566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1566t⟩
theorem c1566tl_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tl.values = true := by
  decide +kernel
theorem c1566tr_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566tr.values = true := by
  decide +kernel
theorem c1566t_closed : every (GhostNGram.checkLocal c1566M c1566S 1) c1566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1566tl c1566tr (by decide +kernel) c1566tl_closed c1566tr_closed
noncomputable def c1566 : VerifiedNonhalting4 := ⟨c1566M,
  GhostNGram.check_neverHalts c1566M c1566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1566t_closed)⟩
noncomputable def c1567M : Machine 4 := unpackMachine4 14121073537
noncomputable def c1567tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fcfc0f030fc3c3f00ff0000c3f0300c3c0f03c
noncomputable def c1567tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc004fffcffff00ffc0cff0f3fcfcff03ffc
noncomputable def c1567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1020) c1567tll c1567tlr
noncomputable def c1567trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c833fd0fff7f0fd03f0430fd3c3f403fd
noncomputable def c1567trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf0ff3cffff03f00ff80ffe3c0fc30ff
noncomputable def c1567tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62) c1567trl c1567trr
noncomputable def c1567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c1567tl c1567tr
noncomputable def c1567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1567t⟩
theorem c1567tll_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tll.values = true := by
  decide +kernel
theorem c1567tlr_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tlr.values = true := by
  decide +kernel
theorem c1567tl_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1020) c1567tll c1567tlr (by decide +kernel) c1567tll_closed c1567tlr_closed
theorem c1567trl_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567trl.values = true := by
  decide +kernel
theorem c1567trr_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567trr.values = true := by
  decide +kernel
theorem c1567tr_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62) c1567trl c1567trr (by decide +kernel) c1567trl_closed c1567trr_closed
theorem c1567t_closed : every (GhostNGram.checkLocal c1567M c1567S 2) c1567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c1567tl c1567tr (by decide +kernel) c1567tl_closed c1567tr_closed
noncomputable def c1567 : VerifiedNonhalting4 := ⟨c1567M,
  GhostNGram.check_neverHalts c1567M c1567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1567t_closed)⟩
noncomputable def c1568M : Machine 4 := unpackMachine4 14121073557
noncomputable def c1568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c010307cf000c3c3033c3c3c
noncomputable def c1568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ff0320ff4ffdfff403e
noncomputable def c1568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1568tl c1568tr
noncomputable def c1568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1568t⟩
theorem c1568tl_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tl.values = true := by
  decide +kernel
theorem c1568tr_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568tr.values = true := by
  decide +kernel
theorem c1568t_closed : every (GhostNGram.checkLocal c1568M c1568S 1) c1568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1568tl c1568tr (by decide +kernel) c1568tl_closed c1568tr_closed
noncomputable def c1568 : VerifiedNonhalting4 := ⟨c1568M,
  GhostNGram.check_neverHalts c1568M c1568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1568t_closed)⟩
noncomputable def c1569M : Machine 4 := unpackMachine4 14121073597
noncomputable def c1569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ff703200f8c0100c0cf0f0f00c1
noncomputable def c1569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1569t⟩
theorem c1569t_closed : every (GhostNGram.checkLocal c1569M c1569S 1) c1569t.values = true := by
  decide +kernel
noncomputable def c1569 : VerifiedNonhalting4 := ⟨c1569M,
  GhostNGram.check_neverHalts c1569M c1569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1569t_closed)⟩
noncomputable def c1570M : Machine 4 := unpackMachine4 15465073217
noncomputable def c1570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f70c13307cc1f3c0c0100c303033c00c1
noncomputable def c1570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cffc0fbc0333ff032cff4ffdfff403e
noncomputable def c1570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1570tl c1570tr
noncomputable def c1570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1570t⟩
theorem c1570tl_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tl.values = true := by
  decide +kernel
theorem c1570tr_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570tr.values = true := by
  decide +kernel
theorem c1570t_closed : every (GhostNGram.checkLocal c1570M c1570S 1) c1570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1570tl c1570tr (by decide +kernel) c1570tl_closed c1570tr_closed
noncomputable def c1570 : VerifiedNonhalting4 := ⟨c1570M,
  GhostNGram.check_neverHalts c1570M c1570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1570t_closed)⟩
noncomputable def c1571M : Machine 4 := unpackMachine4 16105073217
noncomputable def c1571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0040c1f0f7cf000c3c3033c0c01
noncomputable def c1571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0cfc3f33ff0320ff4ffdfff403e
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
noncomputable def c1572M : Machine 4 := unpackMachine4 16681073217
noncomputable def c1572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff00fbffdc0cbc3e0ff7c010307cf000c0cf03004ffd
noncomputable def c1572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1572t⟩
theorem c1572t_closed : every (GhostNGram.checkLocal c1572M c1572S 1) c1572t.values = true := by
  decide +kernel
noncomputable def c1572 : VerifiedNonhalting4 := ⟨c1572M,
  GhostNGram.check_neverHalts c1572M c1572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1572t_closed)⟩
noncomputable def c1573M : Machine 4 := unpackMachine4 18025073217
noncomputable def c1573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff70c13307cc1f3c0c0100c303033c00c1
noncomputable def c1573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff00fc3f33fc03e3ff7ffdc0cb03e
noncomputable def c1573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1573tl c1573tr
noncomputable def c1573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1573t⟩
theorem c1573tl_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tl.values = true := by
  decide +kernel
theorem c1573tr_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573tr.values = true := by
  decide +kernel
theorem c1573t_closed : every (GhostNGram.checkLocal c1573M c1573S 1) c1573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1573tl c1573tr (by decide +kernel) c1573tl_closed c1573tr_closed
noncomputable def c1573 : VerifiedNonhalting4 := ⟨c1573M,
  GhostNGram.check_neverHalts c1573M c1573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1573t_closed)⟩
noncomputable def c1574M : Machine 4 := unpackMachine4 18665073217
noncomputable def c1574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40c133f7cf000c3c3033c0c01
noncomputable def c1574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fc03e3ff7ffdc0cbc33
noncomputable def c1574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1574tl c1574tr
noncomputable def c1574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1574t⟩
theorem c1574tl_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tl.values = true := by
  decide +kernel
theorem c1574tr_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574tr.values = true := by
  decide +kernel
theorem c1574t_closed : every (GhostNGram.checkLocal c1574M c1574S 1) c1574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1574tl c1574tr (by decide +kernel) c1574tl_closed c1574tr_closed
noncomputable def c1574 : VerifiedNonhalting4 := ⟨c1574M,
  GhostNGram.check_neverHalts c1574M c1574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1574t_closed)⟩
noncomputable def c1575M : Machine 4 := unpackMachine4 20521073237
noncomputable def c1575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e33fc0c10ff703203303cc00c0cf00030c01
noncomputable def c1575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1575t⟩
theorem c1575t_closed : every (GhostNGram.checkLocal c1575M c1575S 1) c1575t.values = true := by
  decide +kernel
noncomputable def c1575 : VerifiedNonhalting4 := ⟨c1575M,
  GhostNGram.check_neverHalts c1575M c1575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1575t_closed)⟩
noncomputable def c1576M : Machine 4 := unpackMachine4 20521073297
noncomputable def c1576tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0430010030430cc000c030f000fc003cc
noncomputable def c1576tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3fcf03f003fc03fe00ff4c032000f8c03f
noncomputable def c1576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c1576tl c1576tr
noncomputable def c1576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1576t⟩
theorem c1576tl_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576tl.values = true := by
  decide +kernel
theorem c1576tr_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576tr.values = true := by
  decide +kernel
theorem c1576t_closed : every (GhostNGram.checkLocal c1576M c1576S 2) c1576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c1576tl c1576tr (by decide +kernel) c1576tl_closed c1576tr_closed
noncomputable def c1576 : VerifiedNonhalting4 := ⟨c1576M,
  GhostNGram.check_neverHalts c1576M c1576S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1576t_closed)⟩
noncomputable def c1577M : Machine 4 := unpackMachine4 20521073437
noncomputable def c1577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc3007cfc0ff0ffcf3c3c3c00c3c3033c0cfc
noncomputable def c1577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc03ef0fccff3ff7ffd33f7cfd0ff7032
noncomputable def c1577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c1577tl c1577tr
noncomputable def c1577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1577t⟩
theorem c1577tl_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tl.values = true := by
  decide +kernel
theorem c1577tr_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577tr.values = true := by
  decide +kernel
theorem c1577t_closed : every (GhostNGram.checkLocal c1577M c1577S 1) c1577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c1577tl c1577tr (by decide +kernel) c1577tl_closed c1577tr_closed
noncomputable def c1577 : VerifiedNonhalting4 := ⟨c1577M,
  GhostNGram.check_neverHalts c1577M c1577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1577t_closed)⟩
noncomputable def c1578M : Machine 4 := unpackMachine4 20521073497
noncomputable def c1578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff0ff703200f8c0100c0cf00ff00c1
noncomputable def c1578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1578t⟩
theorem c1578t_closed : every (GhostNGram.checkLocal c1578M c1578S 1) c1578t.values = true := by
  decide +kernel
noncomputable def c1578 : VerifiedNonhalting4 := ⟨c1578M,
  GhostNGram.check_neverHalts c1578M c1578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1578t_closed)⟩
noncomputable def c1579M : Machine 4 := unpackMachine4 20521073537
noncomputable def c1579tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0430fd0fff030010030403fc0cff00ff0000c030f00c3f00ffc
noncomputable def c1579tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffcf03f0c3fcf0ff000f803fe0cff43ffd300c80ffe
noncomputable def c1579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1579tl c1579tr
noncomputable def c1579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1579t⟩
theorem c1579tl_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tl.values = true := by
  decide +kernel
theorem c1579tr_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579tr.values = true := by
  decide +kernel
theorem c1579t_closed : every (GhostNGram.checkLocal c1579M c1579S 2) c1579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1579tl c1579tr (by decide +kernel) c1579tl_closed c1579tr_closed
noncomputable def c1579 : VerifiedNonhalting4 := ⟨c1579M,
  GhostNGram.check_neverHalts c1579M c1579S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1579t_closed)⟩
noncomputable def c1580M : Machine 4 := unpackMachine4 20521073557
noncomputable def c1580t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0fc30ff000f803fd300c803fe03f0430010030430fc000c030f000ff030fd
noncomputable def c1580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c1580t⟩
theorem c1580t_closed : every (GhostNGram.checkLocal c1580M c1580S 2) c1580t.values = true := by
  decide +kernel
noncomputable def c1580 : VerifiedNonhalting4 := ⟨c1580M,
  GhostNGram.check_neverHalts c1580M c1580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1580t_closed)⟩
noncomputable def c1581M : Machine 4 := unpackMachine4 20521073577
noncomputable def c1581tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f403fd0c00400c103f0403fc0cff00ff0000c030f00c3f03ffc
noncomputable def c1581tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffcf03f0c3fcf0ff000f803fe0fff4c03203fc80ffe
noncomputable def c1581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c1581tl c1581tr
noncomputable def c1581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1581t⟩
theorem c1581tl_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tl.values = true := by
  decide +kernel
theorem c1581tr_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581tr.values = true := by
  decide +kernel
theorem c1581t_closed : every (GhostNGram.checkLocal c1581M c1581S 2) c1581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c1581tl c1581tr (by decide +kernel) c1581tl_closed c1581tr_closed
noncomputable def c1581 : VerifiedNonhalting4 := ⟨c1581M,
  GhostNGram.check_neverHalts c1581M c1581S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1581t_closed)⟩
noncomputable def c1582M : Machine 4 := unpackMachine4 21801073217
noncomputable def c1582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ff03200f80c100c0cf030043fd
noncomputable def c1582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1582t⟩
theorem c1582t_closed : every (GhostNGram.checkLocal c1582M c1582S 1) c1582t.values = true := by
  decide +kernel
noncomputable def c1582 : VerifiedNonhalting4 := ⟨c1582M,
  GhostNGram.check_neverHalts c1582M c1582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1582t_closed)⟩
noncomputable def c1583M : Machine 4 := unpackMachine4 23145073217
noncomputable def c1583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff73fd33f7cc1f0f7cfdc304c010304cf000c3030f3c0cc1
noncomputable def c1583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff00cffefffbc3f0ff8cfef3f803efff7032c0fb3fe
noncomputable def c1583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c1583tl c1583tr
noncomputable def c1583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1583t⟩
theorem c1583tl_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tl.values = true := by
  decide +kernel
theorem c1583tr_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583tr.values = true := by
  decide +kernel
theorem c1583t_closed : every (GhostNGram.checkLocal c1583M c1583S 1) c1583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c1583tl c1583tr (by decide +kernel) c1583tl_closed c1583tr_closed
noncomputable def c1583 : VerifiedNonhalting4 := ⟨c1583M,
  GhostNGram.check_neverHalts c1583M c1583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1583t_closed)⟩
noncomputable def c1584M : Machine 4 := unpackMachine4 23337073217
noncomputable def c1584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffdfff43fd33f7cfdcff40c1c307cf000c0cf03007c3d
noncomputable def c1584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffc03000f003f0ff3fe3ffbcfe00f8cfe0ffbffe
noncomputable def c1584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1584tl c1584tr
noncomputable def c1584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1584t⟩
theorem c1584tl_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tl.values = true := by
  decide +kernel
theorem c1584tr_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584tr.values = true := by
  decide +kernel
theorem c1584t_closed : every (GhostNGram.checkLocal c1584M c1584S 1) c1584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1584tl c1584tr (by decide +kernel) c1584tl_closed c1584tr_closed
noncomputable def c1584 : VerifiedNonhalting4 := ⟨c1584M,
  GhostNGram.check_neverHalts c1584M c1584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1584t_closed)⟩
noncomputable def c1585M : Machine 4 := unpackMachine4 23657073217
noncomputable def c1585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff40c130f7cf000c0cf03007c3d
noncomputable def c1585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff00cc3ff0fc3fe3ff8cfe00f80fef3fbffe
noncomputable def c1585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1585tl c1585tr
noncomputable def c1585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1585t⟩
theorem c1585tl_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tl.values = true := by
  decide +kernel
theorem c1585tr_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585tr.values = true := by
  decide +kernel
theorem c1585t_closed : every (GhostNGram.checkLocal c1585M c1585S 1) c1585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1585tl c1585tr (by decide +kernel) c1585tl_closed c1585tr_closed
noncomputable def c1585 : VerifiedNonhalting4 := ⟨c1585M,
  GhostNGram.check_neverHalts c1585M c1585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1585t_closed)⟩
noncomputable def c1586M : Machine 4 := unpackMachine4 23785073217
noncomputable def c1586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff7c3d33f7cfdf3c0c0100c3c3033c00c1
noncomputable def c1586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffef0cfc3ff3f83fec0c803e33f8ffe
noncomputable def c1586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1586tl c1586tr
noncomputable def c1586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1586t⟩
theorem c1586tl_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tl.values = true := by
  decide +kernel
theorem c1586tr_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586tr.values = true := by
  decide +kernel
theorem c1586t_closed : every (GhostNGram.checkLocal c1586M c1586S 1) c1586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1586tl c1586tr (by decide +kernel) c1586tl_closed c1586tr_closed
noncomputable def c1586 : VerifiedNonhalting4 := ⟨c1586M,
  GhostNGram.check_neverHalts c1586M c1586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1586t_closed)⟩
noncomputable def c1587M : Machine 4 := unpackMachine4 24297073217
noncomputable def c1587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd30040c100c0cf0f3c3c3d
noncomputable def c1587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc33f0fccff0ff8ffe00f8cfef3fbffe
noncomputable def c1587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1587tl c1587tr
noncomputable def c1587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1587t⟩
theorem c1587tl_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tl.values = true := by
  decide +kernel
theorem c1587tr_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587tr.values = true := by
  decide +kernel
theorem c1587t_closed : every (GhostNGram.checkLocal c1587M c1587S 1) c1587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1587tl c1587tr (by decide +kernel) c1587tl_closed c1587tr_closed
noncomputable def c1587 : VerifiedNonhalting4 := ⟨c1587M,
  GhostNGram.check_neverHalts c1587M c1587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1587t_closed)⟩
noncomputable def c1588M : Machine 4 := unpackMachine4 24873073217
noncomputable def c1588tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0f43f3d3ff0403c13cf04303d3c0040cf00c00730f0000c030f03c3c000c1
noncomputable def c1588tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0f83f3e000fbc03203cc8303ecfff433fdccff403fdcc3f73cfdf0ff4c032
noncomputable def c1588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212797) c1588tll c1588tlr
noncomputable def c1588trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc3ff30ff3c0fc0fc33ff0cff3f3c00fc3fef3ff80cfe003fbc0fef33f8f3c3
noncomputable def c1588trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fff3ffffcfff3cffc0fff0ffffc3ff0cffcfcff0f3ff3cff00fff33ff
noncomputable def c1588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c1588trl c1588trr
noncomputable def c1588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212798) c1588tl c1588tr
noncomputable def c1588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 5 3 2 0xfcc3f00), c1588t⟩
theorem c1588tll_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tll.values = true := by
  decide +kernel
theorem c1588tlr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tlr.values = true := by
  decide +kernel
theorem c1588tl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212797) c1588tll c1588tlr (by decide +kernel) c1588tll_closed c1588tlr_closed
theorem c1588trl_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trl.values = true := by
  decide +kernel
theorem c1588trr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588trr.values = true := by
  decide +kernel
theorem c1588tr_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c1588trl c1588trr (by decide +kernel) c1588trl_closed c1588trr_closed
theorem c1588t_closed : every (GhostNGram.checkLocal c1588M c1588S 2) c1588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212798) c1588tl c1588tr (by decide +kernel) c1588tl_closed c1588tr_closed
noncomputable def c1588 : VerifiedNonhalting4 := ⟨c1588M,
  GhostNGram.check_neverHalts c1588M c1588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1588t_closed)⟩
noncomputable def c1589M : Machine 4 := unpackMachine4 25193073217
noncomputable def c1589tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff83ffe3fff4c032000f8f0fd00ff43001000c030f000304f3fd
noncomputable def c1589tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcf0fffc0fc30fffc3fcf3ff
noncomputable def c1589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c1589tl c1589tr
noncomputable def c1589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c1589t⟩
theorem c1589tl_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tl.values = true := by
  decide +kernel
theorem c1589tr_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589tr.values = true := by
  decide +kernel
theorem c1589t_closed : every (GhostNGram.checkLocal c1589M c1589S 2) c1589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c1589tl c1589tr (by decide +kernel) c1589tl_closed c1589tr_closed
noncomputable def c1589 : VerifiedNonhalting4 := ⟨c1589M,
  GhostNGram.check_neverHalts c1589M c1589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1589t_closed)⟩
noncomputable def c1590M : Machine 4 := unpackMachine4 25385073217
noncomputable def c1590tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c8003e00ff433fd0fff400c103f040ff0000c030f00c00430fd
noncomputable def c1590tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc33ff3cffc0fff0c3fcf0ff03ff80ff33c0fc03ff
noncomputable def c1590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1022) c1590tl c1590tr
noncomputable def c1590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c1590t⟩
theorem c1590tl_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tl.values = true := by
  decide +kernel
theorem c1590tr_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590tr.values = true := by
  decide +kernel
theorem c1590t_closed : every (GhostNGram.checkLocal c1590M c1590S 2) c1590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1022) c1590tl c1590tr (by decide +kernel) c1590tl_closed c1590tr_closed
noncomputable def c1590 : VerifiedNonhalting4 := ⟨c1590M,
  GhostNGram.check_neverHalts c1590M c1590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1590t_closed)⟩
noncomputable def c1591M : Machine 4 := unpackMachine4 25513073217
noncomputable def c1591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff70320ff7c3d33f4ffd0f04c010307cf000c0cf00fc0c3d
noncomputable def c1591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcfff0fccff0ffc3fef0cccfe00f80fef3f83f3
noncomputable def c1591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1591tl c1591tr
noncomputable def c1591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1591t⟩
theorem c1591tl_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tl.values = true := by
  decide +kernel
theorem c1591tr_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591tr.values = true := by
  decide +kernel
theorem c1591t_closed : every (GhostNGram.checkLocal c1591M c1591S 1) c1591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1591tl c1591tr (by decide +kernel) c1591tl_closed c1591tr_closed
noncomputable def c1591 : VerifiedNonhalting4 := ⟨c1591M,
  GhostNGram.check_neverHalts c1591M c1591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1591t_closed)⟩
noncomputable def c1592M : Machine 4 := unpackMachine4 1321089297
noncomputable def c1592tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x9693f2f6210000000c8040003f2f20101160000805969000743cb49077e5fa11a58000201b49877c6cb00001df9790000877c6cb004580077900000000060248a00001804696001de40969000743c
noncomputable def c1592tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x12c03be51e4cb00ef947b49877e56fa48d000058e000877e56fad240000a1fd2c80000e0a4c580ef8e522c80000e0ad240003d51000803bf2b648d00efcad011603be394002000058e
noncomputable def c1592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1746238895649) c1592tl c1592tr
noncomputable def c1592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3bf203bc0038000), (unpackWindows 11 3 5 0x1246a4cb009665a44b4ad26234b011769200020000), c1592t⟩
theorem c1592tl_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592tl.values = true := by
  decide +kernel
theorem c1592tr_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592tr.values = true := by
  decide +kernel
theorem c1592t_closed : every (GhostNGram.checkLocal c1592M c1592S 2) c1592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1746238895649) c1592tl c1592tr (by decide +kernel) c1592tl_closed c1592tr_closed
noncomputable def c1592 : VerifiedNonhalting4 := ⟨c1592M,
  GhostNGram.check_neverHalts c1592M c1592S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1592t_closed)⟩
noncomputable def c1593M : Machine 4 := unpackMachine4 105089397
noncomputable def c1593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c10f30c0103043f000c00f033c00cc
noncomputable def c1593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0fe0ffb03233f43fd3ff403e
noncomputable def c1593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1593tl c1593tr
noncomputable def c1593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1593t⟩
theorem c1593tl_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tl.values = true := by
  decide +kernel
theorem c1593tr_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593tr.values = true := by
  decide +kernel
theorem c1593t_closed : every (GhostNGram.checkLocal c1593M c1593S 1) c1593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1593tl c1593tr (by decide +kernel) c1593tl_closed c1593tr_closed
noncomputable def c1593 : VerifiedNonhalting4 := ⟨c1593M,
  GhostNGram.check_neverHalts c1593M c1593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1593t_closed)⟩
noncomputable def c1594M : Machine 4 := unpackMachine4 169089397
noncomputable def c1594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf04c0103040cc00c0cf00fc03cc
noncomputable def c1594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c0fe0ffb03233f43fd3ff403e
noncomputable def c1594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1594tl c1594tr
noncomputable def c1594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1594t⟩
theorem c1594tl_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tl.values = true := by
  decide +kernel
theorem c1594tr_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594tr.values = true := by
  decide +kernel
theorem c1594t_closed : every (GhostNGram.checkLocal c1594M c1594S 1) c1594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1594tl c1594tr (by decide +kernel) c1594tl_closed c1594tr_closed
noncomputable def c1594 : VerifiedNonhalting4 := ⟨c1594M,
  GhostNGram.check_neverHalts c1594M c1594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1594t_closed)⟩
noncomputable def c1595M : Machine 4 := unpackMachine4 233089397
noncomputable def c1595tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d30040c10f040cc00c0cf00fc03cc
noncomputable def c1595tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30300f80fe0ff80f20ff4ffdc0c83f2
noncomputable def c1595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1595tl c1595tr
noncomputable def c1595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1595t⟩
theorem c1595tl_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tl.values = true := by
  decide +kernel
theorem c1595tr_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595tr.values = true := by
  decide +kernel
theorem c1595t_closed : every (GhostNGram.checkLocal c1595M c1595S 1) c1595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1595tl c1595tr (by decide +kernel) c1595tl_closed c1595tr_closed
noncomputable def c1595 : VerifiedNonhalting4 := ⟨c1595M,
  GhostNGram.check_neverHalts c1595M c1595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1595t_closed)⟩
noncomputable def c1596M : Machine 4 := unpackMachine4 425089397
noncomputable def c1596tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc330ff0003300c33c03f000c303030c33f0
noncomputable def c1596tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3d3cf43c1cf04fc103070c1cf30c013c04cc1
noncomputable def c1596tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1596tll c1596tlr
noncomputable def c1596trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0fb332c3cb3f2cff4ffdc3f4cfd0ff7032
noncomputable def c1596trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f003300c3030ffb3feccf80fec3f8003
noncomputable def c1596tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c1596trl c1596trr
noncomputable def c1596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1596tl c1596tr
noncomputable def c1596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1596t⟩
theorem c1596tll_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tll.values = true := by
  decide +kernel
theorem c1596tlr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tlr.values = true := by
  decide +kernel
theorem c1596tl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1596tll c1596tlr (by decide +kernel) c1596tll_closed c1596tlr_closed
theorem c1596trl_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596trl.values = true := by
  decide +kernel
theorem c1596trr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596trr.values = true := by
  decide +kernel
theorem c1596tr_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c1596trl c1596trr (by decide +kernel) c1596trl_closed c1596trr_closed
theorem c1596t_closed : every (GhostNGram.checkLocal c1596M c1596S 1) c1596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1596tl c1596tr (by decide +kernel) c1596tl_closed c1596tr_closed
noncomputable def c1596 : VerifiedNonhalting4 := ⟨c1596M,
  GhostNGram.check_neverHalts c1596M c1596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1596t_closed)⟩
noncomputable def c1597M : Machine 4 := unpackMachine4 489089397
noncomputable def c1597tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cccf30ff003330cc33c03f000c00f0c3c33f0
noncomputable def c1597tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f43c1cf04fc103070c1c004c013c04cc1
noncomputable def c1597tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1) c1597tll c1597tlr
noncomputable def c1597trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f2cfcb0320ccb332cff4ffd3cf4cfd0ff4032
noncomputable def c1597trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f3fe0c0f30303fb0fec0f833eccf83fe
noncomputable def c1597tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c1597trl c1597trr
noncomputable def c1597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c1597tl c1597tr
noncomputable def c1597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1597t⟩
theorem c1597tll_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tll.values = true := by
  decide +kernel
theorem c1597tlr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tlr.values = true := by
  decide +kernel
theorem c1597tl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1) c1597tll c1597tlr (by decide +kernel) c1597tll_closed c1597tlr_closed
theorem c1597trl_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597trl.values = true := by
  decide +kernel
theorem c1597trr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597trr.values = true := by
  decide +kernel
theorem c1597tr_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c1597trl c1597trr (by decide +kernel) c1597trl_closed c1597trr_closed
theorem c1597t_closed : every (GhostNGram.checkLocal c1597M c1597S 1) c1597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c1597tl c1597tr (by decide +kernel) c1597tl_closed c1597tr_closed
noncomputable def c1597 : VerifiedNonhalting4 := ⟨c1597M,
  GhostNGram.check_neverHalts c1597M c1597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1597t_closed)⟩
noncomputable def c1598M : Machine 4 := unpackMachine4 553089397
noncomputable def c1598tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff003330cc33c03f000c00f0c3c33f0
noncomputable def c1598tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf73c13f04c3dc304cc13004f0103043c1
noncomputable def c1598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13260) c1598tll c1598tlr
noncomputable def c1598trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfb332c3cb3f200cb0320ff73fd3ff4c32
noncomputable def c1598trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03cff8303cc0f0fe0cfb33e03f83fe
noncomputable def c1598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c1598trl c1598trr
noncomputable def c1598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1598tl c1598tr
noncomputable def c1598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1598t⟩
theorem c1598tll_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tll.values = true := by
  decide +kernel
theorem c1598tlr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tlr.values = true := by
  decide +kernel
theorem c1598tl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13260) c1598tll c1598tlr (by decide +kernel) c1598tll_closed c1598tlr_closed
theorem c1598trl_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598trl.values = true := by
  decide +kernel
theorem c1598trr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598trr.values = true := by
  decide +kernel
theorem c1598tr_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c1598trl c1598trr (by decide +kernel) c1598trl_closed c1598trr_closed
theorem c1598t_closed : every (GhostNGram.checkLocal c1598M c1598S 1) c1598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1598tl c1598tr (by decide +kernel) c1598tl_closed c1598tr_closed
noncomputable def c1598 : VerifiedNonhalting4 := ⟨c1598M,
  GhostNGram.check_neverHalts c1598M c1598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1598t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part118
