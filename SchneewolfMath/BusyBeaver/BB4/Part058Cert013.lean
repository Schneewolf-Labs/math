import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part058
noncomputable def c1550M : Machine 4 := unpackMachine4 869101287
noncomputable def c1550tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc403f13cfc7f00c00000f0003c0300031
noncomputable def c1550tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00cc30fefc3f83032cc0f400fdf03f73032
noncomputable def c1550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1550tl c1550tr
noncomputable def c1550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1550t⟩
theorem c1550tl_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550tl.values = true := by
  decide +kernel
theorem c1550tr_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550tr.values = true := by
  decide +kernel
theorem c1550t_closed : every (GhostNGram.checkLocal c1550M c1550S 2) c1550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1550tl c1550tr (by decide +kernel) c1550tl_closed c1550tr_closed
noncomputable def c1550 : VerifiedNonhalting4 := ⟨c1550M,
  GhostNGram.check_neverHalts c1550M c1550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1550t_closed)⟩
noncomputable def c1551M : Machine 4 := unpackMachine4 933101287
noncomputable def c1551tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303d00fc4f3f1fcfc7f00c00000f0003c0300031
noncomputable def c1551tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f033f00cf30333c0cc30fe003f7c0fd0c0cbf0fe
noncomputable def c1551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c1551tl c1551tr
noncomputable def c1551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1551t⟩
theorem c1551tl_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tl.values = true := by
  decide +kernel
theorem c1551tr_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551tr.values = true := by
  decide +kernel
theorem c1551t_closed : every (GhostNGram.checkLocal c1551M c1551S 2) c1551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c1551tl c1551tr (by decide +kernel) c1551tl_closed c1551tr_closed
noncomputable def c1551 : VerifiedNonhalting4 := ⟨c1551M,
  GhostNGram.check_neverHalts c1551M c1551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1551t_closed)⟩
noncomputable def c1552M : Machine 4 := unpackMachine4 1061101287
noncomputable def c1552tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f10c0f4f30c3fc3000313cf00ffc000000f0003c300f00c
noncomputable def c1552tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3f3f3fcfc033f03cfccf30c0c830fe0fcf400fd033f43cfe
noncomputable def c1552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c1552tl c1552tr
noncomputable def c1552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c1552t⟩
theorem c1552tl_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tl.values = true := by
  decide +kernel
theorem c1552tr_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552tr.values = true := by
  decide +kernel
theorem c1552t_closed : every (GhostNGram.checkLocal c1552M c1552S 2) c1552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c1552tl c1552tr (by decide +kernel) c1552tl_closed c1552tr_closed
noncomputable def c1552 : VerifiedNonhalting4 := ⟨c1552M,
  GhostNGram.check_neverHalts c1552M c1552S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1552t_closed)⟩
noncomputable def c1553M : Machine 4 := unpackMachine4 1189101287
noncomputable def c1553t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fef00ccf0f2003f43032fc3c8003100fc4f00c00000f000fc030303d
noncomputable def c1553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1553t⟩
theorem c1553t_closed : every (GhostNGram.checkLocal c1553M c1553S 2) c1553t.values = true := by
  decide +kernel
noncomputable def c1553 : VerifiedNonhalting4 := ⟨c1553M,
  GhostNGram.check_neverHalts c1553M c1553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1553t_closed)⟩
noncomputable def c1554M : Machine 4 := unpackMachine4 165101487
noncomputable def c1554tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f1f00c403f13cfc7f03c00000f0003c0f00031
noncomputable def c1554tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00c30fefc3f83032cc0f400fdf03f73032
noncomputable def c1554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c1554tl c1554tr
noncomputable def c1554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c1554t⟩
theorem c1554tl_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tl.values = true := by
  decide +kernel
theorem c1554tr_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554tr.values = true := by
  decide +kernel
theorem c1554t_closed : every (GhostNGram.checkLocal c1554M c1554S 2) c1554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c1554tl c1554tr (by decide +kernel) c1554tl_closed c1554tr_closed
noncomputable def c1554 : VerifiedNonhalting4 := ⟨c1554M,
  GhostNGram.check_neverHalts c1554M c1554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1554t_closed)⟩
noncomputable def c1555M : Machine 4 := unpackMachine4 293101487
noncomputable def c1555tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc4303dc0fc7c3f13cfc40031c00c4f03c00000f000fc0f003f1
noncomputable def c1555tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c003fc00ff0fe0000f00030c0c830fe003f700fdf03f730fe
noncomputable def c1555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208957) c1555tl c1555tr
noncomputable def c1555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c1555t⟩
theorem c1555tl_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tl.values = true := by
  decide +kernel
theorem c1555tr_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555tr.values = true := by
  decide +kernel
theorem c1555t_closed : every (GhostNGram.checkLocal c1555M c1555S 2) c1555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208957) c1555tl c1555tr (by decide +kernel) c1555tl_closed c1555tr_closed
noncomputable def c1555 : VerifiedNonhalting4 := ⟨c1555M,
  GhostNGram.check_neverHalts c1555M c1555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1555t_closed)⟩
noncomputable def c1556M : Machine 4 := unpackMachine4 421101487
noncomputable def c1556t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc00c00fd0c0c830fe000c403f100000f0003c0f0303d
noncomputable def c1556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c1556t⟩
theorem c1556t_closed : every (GhostNGram.checkLocal c1556M c1556S 2) c1556t.values = true := by
  decide +kernel
noncomputable def c1556 : VerifiedNonhalting4 := ⟨c1556M,
  GhostNGram.check_neverHalts c1556M c1556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1556t_closed)⟩
noncomputable def c1557M : Machine 4 := unpackMachine4 933101487
noncomputable def c1557t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0cc00fd0c0c830fe000c403f100000f0003c0f0303d
noncomputable def c1557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1557t⟩
theorem c1557t_closed : every (GhostNGram.checkLocal c1557M c1557S 2) c1557t.values = true := by
  decide +kernel
noncomputable def c1557 : VerifiedNonhalting4 := ⟨c1557M,
  GhostNGram.check_neverHalts c1557M c1557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1557t_closed)⟩
noncomputable def c1558M : Machine 4 := unpackMachine4 1189101487
noncomputable def c1558t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fefc0cc30fe003f430323c3f8003100fc4f03c00000f000fc0f0303d
noncomputable def c1558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c1558t⟩
theorem c1558t_closed : every (GhostNGram.checkLocal c1558M c1558S 2) c1558t.values = true := by
  decide +kernel
noncomputable def c1558 : VerifiedNonhalting4 := ⟨c1558M,
  GhostNGram.check_neverHalts c1558M c1558S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1558t_closed)⟩
noncomputable def c1559M : Machine 4 := unpackMachine4 40301207
noncomputable def c1559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffe30c8cfe3ff7cfd0ff7ffd03f4c3df0f40310003c000fc4cfd
noncomputable def c1559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1559t⟩
theorem c1559t_closed : every (GhostNGram.checkLocal c1559M c1559S 1) c1559t.values = true := by
  decide +kernel
noncomputable def c1559 : VerifiedNonhalting4 := ⟨c1559M,
  GhostNGram.check_neverHalts c1559M c1559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1559t_closed)⟩
noncomputable def c1560M : Machine 4 := unpackMachine4 43501207
noncomputable def c1560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fd33f43f10003c0000c4c3d
noncomputable def c1560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffe33fbcfe3ffbc323ff7ffd30cbc3e
noncomputable def c1560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1560tl c1560tr
noncomputable def c1560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1560t⟩
theorem c1560tl_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tl.values = true := by
  decide +kernel
theorem c1560tr_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560tr.values = true := by
  decide +kernel
theorem c1560t_closed : every (GhostNGram.checkLocal c1560M c1560S 1) c1560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1560tl c1560tr (by decide +kernel) c1560tl_closed c1560tr_closed
noncomputable def c1560 : VerifiedNonhalting4 := ⟨c1560M,
  GhostNGram.check_neverHalts c1560M c1560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1560t_closed)⟩
noncomputable def c1561M : Machine 4 := unpackMachine4 1326701227
noncomputable def c1561tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cc03330cc0f3000c0003000f00300c
noncomputable def c1561tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f4ff1ffc43f1c0c4c31f0c73f1
noncomputable def c1561tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c1561tll c1561tlr
noncomputable def c1561trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff7cfd03f70fd33f43fd
noncomputable def c1561trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33cffef0c8cfef3fbffe
noncomputable def c1561tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1561trl c1561trr
noncomputable def c1561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c1561tl c1561tr
noncomputable def c1561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1561t⟩
theorem c1561tll_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tll.values = true := by
  decide +kernel
theorem c1561tlr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tlr.values = true := by
  decide +kernel
theorem c1561tl_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c1561tll c1561tlr (by decide +kernel) c1561tll_closed c1561tlr_closed
theorem c1561trl_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561trl.values = true := by
  decide +kernel
theorem c1561trr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561trr.values = true := by
  decide +kernel
theorem c1561tr_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1561trl c1561trr (by decide +kernel) c1561trl_closed c1561trr_closed
theorem c1561t_closed : every (GhostNGram.checkLocal c1561M c1561S 1) c1561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c1561tl c1561tr (by decide +kernel) c1561tl_closed c1561tr_closed
noncomputable def c1561 : VerifiedNonhalting4 := ⟨c1561M,
  GhostNGram.check_neverHalts c1561M c1561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1561t_closed)⟩
noncomputable def c1562M : Machine 4 := unpackMachine4 1326701287
noncomputable def c1562tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x331955b77342c6556ddcd171955b7734cc640155cd0b1900557345c640155cd24e955b77345c640000c224e900003082c640000c21d9480001000000000040005480001008e5200004024e90055734
noncomputable def c1562tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x24e955b76ad5c72000aa9731c8002aa593b2000aa940005db7695000a000aa94b1c8002aa500000155a540000aad2810000dbb4a073195db77342c6576ddcd17195db773400000008a0400055b7695
noncomputable def c1562tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2536544892724) c1562tlll c1562tllr
noncomputable def c1562tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28aadbc55c64dbb56e731936ed5b993a4dbb56e57190aad5b9cc642ab56e4b1936ed5b993a42ab56e57195db76adcc6576ddab64e95db76ad5c6556ddab731955b76ad2c6576ddab4b190aad5b9
noncomputable def c1562tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x749c001b3263270006cc95c72dbb6f164ecb6edbc52c72dbb6f1731cb6edbc57496dbb6f1731c8aadbc5000adbb6f14b1c8aadbc58c962ab6f164ec8aadbc55c722ab6f16325b6edbc5
noncomputable def c1562tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2002942352325) c1562tlrl c1562tlrr
noncomputable def c1562tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762715010733) c1562tll c1562tlr
noncomputable def c1562trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x232755b76e58e620155b95d2755b76e592e20155b9632700556e501620155b95d9880556e58e62dbb73264b8b6edcc97662dbb732632736edcc992e2001b325d2736edcc90162dbb7325d2700556e5
noncomputable def c1562trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1d2580558b65c72000126800280558b693b2000126a398ddb76e5000a0001228b1c800049a92e376ddb963275db76e5016376ddb96398d5b76e592e356ddb95d98d5b76e5749d76ddb95d98ddb76e5
noncomputable def c1562trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23846418149) c1562trll c1562trlr
noncomputable def c1562trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1d2700029575c7376de2db31cddb78b693b376de2d9d25ddb78b68c9776de2d8b1cddb78b6cc7356de2d8b1cd5b78b65c7356de2da325d5b78b6000b56de2d9d25d5b78b693b356de2d8002ddb78b6
noncomputable def c1562trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x7662dbb657e398b6ed95f0162dbb657dd2736ed95f8c9cdbb657e4b8b6ed95f76622ab657c0588aad95f92e22ab657dd270aad95f0162000a55e4b880029578c9c2ab657e3988aad95f
noncomputable def c1562trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2415650679127) c1562trrl c1562trrr
noncomputable def c1562tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2415248365750) c1562trl c1562trr
noncomputable def c1562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23756565705) c1562tl c1562tr
noncomputable def c1562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x176deadb80556dda2ab40010000), (unpackWindows 18 3 5 0x331cae392c7327673192e322c65274a398bb3192e202c63273a4e8c96e92c0028000), c1562t⟩
theorem c1562tlll_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tlll.values = true := by
  decide +kernel
theorem c1562tllr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tllr.values = true := by
  decide +kernel
theorem c1562tll_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2536544892724) c1562tlll c1562tllr (by decide +kernel) c1562tlll_closed c1562tllr_closed
theorem c1562tlrl_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tlrl.values = true := by
  decide +kernel
theorem c1562tlrr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tlrr.values = true := by
  decide +kernel
theorem c1562tlr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2002942352325) c1562tlrl c1562tlrr (by decide +kernel) c1562tlrl_closed c1562tlrr_closed
theorem c1562tl_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762715010733) c1562tll c1562tlr (by decide +kernel) c1562tll_closed c1562tlr_closed
theorem c1562trll_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562trll.values = true := by
  decide +kernel
theorem c1562trlr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562trlr.values = true := by
  decide +kernel
theorem c1562trl_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23846418149) c1562trll c1562trlr (by decide +kernel) c1562trll_closed c1562trlr_closed
theorem c1562trrl_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562trrl.values = true := by
  decide +kernel
theorem c1562trrr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562trrr.values = true := by
  decide +kernel
theorem c1562trr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2415650679127) c1562trrl c1562trrr (by decide +kernel) c1562trrl_closed c1562trrr_closed
theorem c1562tr_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2415248365750) c1562trl c1562trr (by decide +kernel) c1562trl_closed c1562trr_closed
theorem c1562t_closed : every (GhostNGram.checkLocal c1562M c1562S 2) c1562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23756565705) c1562tl c1562tr (by decide +kernel) c1562tl_closed c1562tr_closed
noncomputable def c1562 : VerifiedNonhalting4 := ⟨c1562M,
  GhostNGram.check_neverHalts c1562M c1562S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1562t_closed)⟩
noncomputable def c1563M : Machine 4 := unpackMachine4 1326701327
noncomputable def c1563tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3c00ff00f0c00f300fcc03cc003f000f00000003c000fc003fc00
noncomputable def c1563tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc030f00cfff00000cf0033c3c0fcf03ccc0f0303f0c0ff303cfc0
noncomputable def c1563tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261888) c1563tlll c1563tllr
noncomputable def c1563tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0333f0ccf3c30ff0cffc33c30c3cc30fc0cf30303c0cff033f30c
noncomputable def c1563tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccc7f331fc0c4fc31ff0c7ffcc000c7f3ccff333c3ccf3f30f031
noncomputable def c1563tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249036) c1563tlrl c1563tlrr
noncomputable def c1563tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258060) c1563tll c1563tlr
noncomputable def c1563trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccf4ff3d3f0f7fc3d3ccf4f03dfc0f40ff1ffcc403f10c0f43c3d
noncomputable def c1563trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff40ffd00ff433fd3cff43cfd3f3f4f0fd003f430fdfc3f7fcfd
noncomputable def c1563trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261949) c1563trll c1563trlr
noncomputable def c1563trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcbfff2ffccbf0f2ff3c83c32ff0c830323fff7fffdfc0cbf332
noncomputable def c1563trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3cff0f3c33cfccf3c03cfc0f0f3f833fe0fff8f30f
noncomputable def c1563trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c1563trrl c1563trrr
noncomputable def c1563tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c1563trl c1563trr
noncomputable def c1563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65329) c1563tl c1563tr
noncomputable def c1563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c1563t⟩
theorem c1563tlll_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563tlll.values = true := by
  decide +kernel
theorem c1563tllr_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563tllr.values = true := by
  decide +kernel
theorem c1563tll_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261888) c1563tlll c1563tllr (by decide +kernel) c1563tlll_closed c1563tllr_closed
theorem c1563tlrl_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563tlrl.values = true := by
  decide +kernel
theorem c1563tlrr_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563tlrr.values = true := by
  decide +kernel
theorem c1563tlr_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249036) c1563tlrl c1563tlrr (by decide +kernel) c1563tlrl_closed c1563tlrr_closed
theorem c1563tl_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258060) c1563tll c1563tlr (by decide +kernel) c1563tll_closed c1563tlr_closed
theorem c1563trll_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563trll.values = true := by
  decide +kernel
theorem c1563trlr_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563trlr.values = true := by
  decide +kernel
theorem c1563trl_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261949) c1563trll c1563trlr (by decide +kernel) c1563trll_closed c1563trlr_closed
theorem c1563trrl_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563trrl.values = true := by
  decide +kernel
theorem c1563trrr_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563trrr.values = true := by
  decide +kernel
theorem c1563trr_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c1563trrl c1563trrr (by decide +kernel) c1563trrl_closed c1563trrr_closed
theorem c1563tr_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c1563trl c1563trr (by decide +kernel) c1563trl_closed c1563trr_closed
theorem c1563t_closed : every (GhostNGram.checkLocal c1563M c1563S 2) c1563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65329) c1563tl c1563tr (by decide +kernel) c1563tl_closed c1563tr_closed
noncomputable def c1563 : VerifiedNonhalting4 := ⟨c1563M,
  GhostNGram.check_neverHalts c1563M c1563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1563t_closed)⟩
noncomputable def c1564M : Machine 4 := unpackMachine4 1326701347
noncomputable def c1564tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300cf033cc0cf03fc0cc03f000003000f0030c0
noncomputable def c1564tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4c31f0c4f31cf33fccfc330ccf330031
noncomputable def c1564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13068) c1564tll c1564tlr
noncomputable def c1564trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd30cbcfd0ff4ffdfcf40fd30f7c3d3cf4cfd
noncomputable def c1564trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccfffc8cfe3ccbf32f3c8ffe
noncomputable def c1564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1564trl c1564trr
noncomputable def c1564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1564tl c1564tr
noncomputable def c1564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1564t⟩
theorem c1564tll_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tll.values = true := by
  decide +kernel
theorem c1564tlr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tlr.values = true := by
  decide +kernel
theorem c1564tl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13068) c1564tll c1564tlr (by decide +kernel) c1564tll_closed c1564tlr_closed
theorem c1564trl_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564trl.values = true := by
  decide +kernel
theorem c1564trr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564trr.values = true := by
  decide +kernel
theorem c1564tr_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1564trl c1564trr (by decide +kernel) c1564trl_closed c1564trr_closed
theorem c1564t_closed : every (GhostNGram.checkLocal c1564M c1564S 1) c1564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1564tl c1564tr (by decide +kernel) c1564tl_closed c1564tr_closed
noncomputable def c1564 : VerifiedNonhalting4 := ⟨c1564M,
  GhostNGram.check_neverHalts c1564M c1564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1564t_closed)⟩
noncomputable def c1565M : Machine 4 := unpackMachine4 1326701367
noncomputable def c1565tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c64a529d50b1dd54a5382c762aa94e0b1d80555382c640000c20b1900557340000000040005480001008e520000400b1da94a538
noncomputable def c1565tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28002aa500000155a5400055b76950000aadda5400036ed2812c642aa9d50000000228100002ab4a0400056ed281
noncomputable def c1565tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762714564436) c1565tll c1565tlr
noncomputable def c1565trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c720001268058d54aaed01622aaabb4002800048a0162001b32405880556e5000a2ab6f14002a955bc5000b5556f14058a94aaed
noncomputable def c1565trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x58d55595f0162000a55c0588aad95f0162a55657c058d54edca000b56de2d8002aab78b60162a53b7280588aaedca
noncomputable def c1565tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671439030) c1565trl c1565trr
noncomputable def c1565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763564665509) c1565tl c1565tr
noncomputable def c1565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xaadeadbd55552aa01545568aaaaa94a5280010000), (unpackWindows 4 3 5 0x2c7202c40028000), c1565t⟩
theorem c1565tll_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565tll.values = true := by
  decide +kernel
theorem c1565tlr_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565tlr.values = true := by
  decide +kernel
theorem c1565tl_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762714564436) c1565tll c1565tlr (by decide +kernel) c1565tll_closed c1565tlr_closed
theorem c1565trl_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565trl.values = true := by
  decide +kernel
theorem c1565trr_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565trr.values = true := by
  decide +kernel
theorem c1565tr_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671439030) c1565trl c1565trr (by decide +kernel) c1565trl_closed c1565trr_closed
theorem c1565t_closed : every (GhostNGram.checkLocal c1565M c1565S 2) c1565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763564665509) c1565tl c1565tr (by decide +kernel) c1565tl_closed c1565tr_closed
noncomputable def c1565 : VerifiedNonhalting4 := ⟨c1565M,
  GhostNGram.check_neverHalts c1565M c1565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1565t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part058
