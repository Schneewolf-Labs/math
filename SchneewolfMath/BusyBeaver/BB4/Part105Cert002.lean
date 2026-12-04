import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part105
noncomputable def c325M : Machine 4 := unpackMachine4 21582344817
noncomputable def c325tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc100f4cc10f073c133c00c100c00f0c3c30c1
noncomputable def c325tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccec0cc03fcff4c0203f70fd0ff4c0e
noncomputable def c325t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c325tl c325tr
noncomputable def c325S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c325t⟩
theorem c325tl_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tl.values = true := by
  decide +kernel
theorem c325tr_closed : every (GhostNGram.checkLocal c325M c325S 1) c325tr.values = true := by
  decide +kernel
theorem c325t_closed : every (GhostNGram.checkLocal c325M c325S 1) c325t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c325tl c325tr (by decide +kernel) c325tl_closed c325tr_closed
noncomputable def c325 : VerifiedNonhalting4 := ⟨c325M,
  GhostNGram.check_neverHalts c325M c325S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c325t_closed)⟩
noncomputable def c326M : Machine 4 := unpackMachine4 21646344817
noncomputable def c326tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3308fc230080fd0ff4f0200f40c10f04cf000c00f03fc033d
noncomputable def c326tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffc33f00ff03fccff333c3ccfce3c38ccec0cf3f3
noncomputable def c326t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c326tl c326tr
noncomputable def c326S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c326t⟩
theorem c326tl_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tl.values = true := by
  decide +kernel
theorem c326tr_closed : every (GhostNGram.checkLocal c326M c326S 1) c326tr.values = true := by
  decide +kernel
theorem c326t_closed : every (GhostNGram.checkLocal c326M c326S 1) c326t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c326tl c326tr (by decide +kernel) c326tl_closed c326tr_closed
noncomputable def c326 : VerifiedNonhalting4 := ⟨c326M,
  GhostNGram.check_neverHalts c326M c326S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c326t_closed)⟩
noncomputable def c327M : Machine 4 := unpackMachine4 21710344817
noncomputable def c327tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43c100f40fd0fc0ff000c00f033c00c1
noncomputable def c327tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfff03fc3fc3ffc0cccf33038cce3f3803f
noncomputable def c327t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c327tl c327tr
noncomputable def c327S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c327t⟩
theorem c327tl_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tl.values = true := by
  decide +kernel
theorem c327tr_closed : every (GhostNGram.checkLocal c327M c327S 1) c327tr.values = true := by
  decide +kernel
theorem c327t_closed : every (GhostNGram.checkLocal c327M c327S 1) c327t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c327tl c327tr (by decide +kernel) c327tl_closed c327tr_closed
noncomputable def c327 : VerifiedNonhalting4 := ⟨c327M,
  GhostNGram.check_neverHalts c327M c327S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c327t_closed)⟩
noncomputable def c328M : Machine 4 := unpackMachine4 21275144817
noncomputable def c328tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa5ac00028640000003201000069b4804002000058da1080000806d4200002010000000060000000d369021080000806d6a0000201
noncomputable def c328tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x200069af000803620b80458006c4e0001883920c045800030200126c428e409a00d8b414d2c001ad840001b10712
noncomputable def c328t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 537736629) c328tl c328tr
noncomputable def c328S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xd801a66c400030000), (unpackWindows 10 3 5 0x296b2696b5a804d0004da84a10842100020000), c328t⟩
theorem c328tl_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tl.values = true := by
  decide +kernel
theorem c328tr_closed : every (GhostNGram.checkLocal c328M c328S 2) c328tr.values = true := by
  decide +kernel
theorem c328t_closed : every (GhostNGram.checkLocal c328M c328S 2) c328t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 537736629) c328tl c328tr (by decide +kernel) c328tl_closed c328tr_closed
noncomputable def c328 : VerifiedNonhalting4 := ⟨c328M,
  GhostNGram.check_neverHalts c328M c328S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c328t_closed)⟩
noncomputable def c329M : Machine 4 := unpackMachine4 21403144817
noncomputable def c329t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc03f00cc00e3038c33000803d03f40c100c00f00f04c02
noncomputable def c329S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c329t⟩
theorem c329t_closed : every (GhostNGram.checkLocal c329M c329S 1) c329t.values = true := by
  decide +kernel
noncomputable def c329 : VerifiedNonhalting4 := ⟨c329M,
  GhostNGram.check_neverHalts c329M c329S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c329t_closed)⟩
noncomputable def c330M : Machine 4 := unpackMachine4 20516744817
noncomputable def c330t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3e00fcc0233f7cfd30f83c100f40f000c3c3003040fd
noncomputable def c330S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c330t⟩
theorem c330t_closed : every (GhostNGram.checkLocal c330M c330S 1) c330t.values = true := by
  decide +kernel
noncomputable def c330 : VerifiedNonhalting4 := ⟨c330M,
  GhostNGram.check_neverHalts c330M c330S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c330t_closed)⟩
noncomputable def c331M : Machine 4 := unpackMachine4 20519944817
noncomputable def c331tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300c100f07c0013c00400c1f03c00001000c000f0c03c30001
noncomputable def c331tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc00fc30020c0fb303e003f700fdf0f04f3c1000f7c0fd
noncomputable def c331t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197569) c331tl c331tr
noncomputable def c331S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c331t⟩
theorem c331tl_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tl.values = true := by
  decide +kernel
theorem c331tr_closed : every (GhostNGram.checkLocal c331M c331S 2) c331tr.values = true := by
  decide +kernel
theorem c331t_closed : every (GhostNGram.checkLocal c331M c331S 2) c331t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197569) c331tl c331tr (by decide +kernel) c331tl_closed c331tr_closed
noncomputable def c331 : VerifiedNonhalting4 := ⟨c331M,
  GhostNGram.check_neverHalts c331M c331S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c331t_closed)⟩
noncomputable def c332M : Machine 4 := unpackMachine4 20654344817
noncomputable def c332tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c1c0f07c0010030700c1f03c00001000c000f0c03c30001
noncomputable def c332tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc00fc303ecc0f8f003c03f7c0fd3cf04003d003f43002
noncomputable def c332t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246721) c332tl c332tr
noncomputable def c332S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c332t⟩
theorem c332tl_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tl.values = true := by
  decide +kernel
theorem c332tr_closed : every (GhostNGram.checkLocal c332M c332S 2) c332tr.values = true := by
  decide +kernel
theorem c332t_closed : every (GhostNGram.checkLocal c332M c332S 2) c332t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246721) c332tl c332tr (by decide +kernel) c332tl_closed c332tr_closed
noncomputable def c332 : VerifiedNonhalting4 := ⟨c332M,
  GhostNGram.check_neverHalts c332M c332S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c332t_closed)⟩
noncomputable def c333M : Machine 4 := unpackMachine4 20718344817
noncomputable def c333t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00c03f3008c3e300c03d03f40c100c00f00f07002
noncomputable def c333S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c333t⟩
theorem c333t_closed : every (GhostNGram.checkLocal c333M c333S 1) c333t.values = true := by
  decide +kernel
noncomputable def c333 : VerifiedNonhalting4 := ⟨c333M,
  GhostNGram.check_neverHalts c333M c333S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c333t_closed)⟩
noncomputable def c334M : Machine 4 := unpackMachine4 20782344817
noncomputable def c334tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c1000f403c1c0f07c3c1f03c000c1000c000f0c03c300c1
noncomputable def c334tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc00ff0003f000cf0030c0fb303ec03f7c0fd0c0080003
noncomputable def c334t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c334tl c334tr
noncomputable def c334S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0x3f30fcc00), c334t⟩
theorem c334tl_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tl.values = true := by
  decide +kernel
theorem c334tr_closed : every (GhostNGram.checkLocal c334M c334S 2) c334tr.values = true := by
  decide +kernel
theorem c334t_closed : every (GhostNGram.checkLocal c334M c334S 2) c334t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c334tl c334tr (by decide +kernel) c334tl_closed c334tr_closed
noncomputable def c334 : VerifiedNonhalting4 := ⟨c334M,
  GhostNGram.check_neverHalts c334M c334S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c334t_closed)⟩
noncomputable def c335M : Machine 4 := unpackMachine4 21038344817
noncomputable def c335t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0230fbc030f0403d00c00f003040fd
noncomputable def c335S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c335t⟩
theorem c335t_closed : every (GhostNGram.checkLocal c335M c335S 1) c335t.values = true := by
  decide +kernel
noncomputable def c335 : VerifiedNonhalting4 := ⟨c335M,
  GhostNGram.check_neverHalts c335M c335S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c335t_closed)⟩
noncomputable def c336M : Machine 4 := unpackMachine4 21230344817
noncomputable def c336t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cc03f30fbcfd300bc3e03f43c100f40f000c3c300304cfd
noncomputable def c336S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c336t⟩
theorem c336t_closed : every (GhostNGram.checkLocal c336M c336S 1) c336t.values = true := by
  decide +kernel
noncomputable def c336 : VerifiedNonhalting4 := ⟨c336M,
  GhostNGram.check_neverHalts c336M c336S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c336t_closed)⟩
noncomputable def c337M : Machine 4 := unpackMachine4 21294344817
noncomputable def c337tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0703c1fc00400c1c03040001c000700f0000c000f0f03c3c001
noncomputable def c337tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff003f0c0fb303e3c0cf00fdf03f4003d3cf07f3c1003f43002
noncomputable def c337t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246721) c337tl c337tr
noncomputable def c337S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fcc00), c337t⟩
theorem c337tl_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tl.values = true := by
  decide +kernel
theorem c337tr_closed : every (GhostNGram.checkLocal c337M c337S 2) c337tr.values = true := by
  decide +kernel
theorem c337t_closed : every (GhostNGram.checkLocal c337M c337S 2) c337t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246721) c337tl c337tr (by decide +kernel) c337tl_closed c337tr_closed
noncomputable def c337 : VerifiedNonhalting4 := ⟨c337M,
  GhostNGram.check_neverHalts c337M c337S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c337t_closed)⟩
noncomputable def c338M : Machine 4 := unpackMachine4 21422344817
noncomputable def c338t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0230fbc330f0403d00c00f003040fd
noncomputable def c338S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c338t⟩
theorem c338t_closed : every (GhostNGram.checkLocal c338M c338S 1) c338t.values = true := by
  decide +kernel
noncomputable def c338 : VerifiedNonhalting4 := ⟨c338M,
  GhostNGram.check_neverHalts c338M c338S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c338t_closed)⟩
noncomputable def c339M : Machine 4 := unpackMachine4 21614344817
noncomputable def c339t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3300fcc3ef3f4c02f0f803d03f40c100c00f00f04cfd
noncomputable def c339S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c339t⟩
theorem c339t_closed : every (GhostNGram.checkLocal c339M c339S 1) c339t.values = true := by
  decide +kernel
noncomputable def c339 : VerifiedNonhalting4 := ⟨c339M,
  GhostNGram.check_neverHalts c339M c339S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c339t_closed)⟩
noncomputable def c340M : Machine 4 := unpackMachine4 21307144817
noncomputable def c340tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f43002003f4c0fd033f403c10cf040cf0000c000f000304003d
noncomputable def c340tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0f3f033f8ccfe03ccf3f3e003fb303e0cf08303e0fcf8c0fe
noncomputable def c340t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c340tl c340tr
noncomputable def c340S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c340t⟩
theorem c340tl_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tl.values = true := by
  decide +kernel
theorem c340tr_closed : every (GhostNGram.checkLocal c340M c340S 2) c340tr.values = true := by
  decide +kernel
theorem c340t_closed : every (GhostNGram.checkLocal c340M c340S 2) c340t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c340tl c340tr (by decide +kernel) c340tl_closed c340tr_closed
noncomputable def c340 : VerifiedNonhalting4 := ⟨c340M,
  GhostNGram.check_neverHalts c340M c340S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c340t_closed)⟩
noncomputable def c341M : Machine 4 := unpackMachine4 23108744817
noncomputable def c341tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333dc0f433d3f043c1cf0403dc3070f0030733000c303003c0cc1
noncomputable def c341tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33f3c0c303cc0c03f303b0c23308f02c3f4c020308f0e
noncomputable def c341t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c341tl c341tr
noncomputable def c341S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c341t⟩
theorem c341tl_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tl.values = true := by
  decide +kernel
theorem c341tr_closed : every (GhostNGram.checkLocal c341M c341S 1) c341tr.values = true := by
  decide +kernel
theorem c341t_closed : every (GhostNGram.checkLocal c341M c341S 1) c341t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c341tl c341tr (by decide +kernel) c341tl_closed c341tr_closed
noncomputable def c341 : VerifiedNonhalting4 := ⟨c341M,
  GhostNGram.check_neverHalts c341M c341S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c341t_closed)⟩
noncomputable def c342M : Machine 4 := unpackMachine4 23118344817
noncomputable def c342tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f4003dc00f433c1c0f04c3c1ccf04c0c10030700c1c03c00030c00c000f0303c003c1
noncomputable def c342tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3003fccc0c003f30c0c0303c0c0c3303cc038c0c20c03800c2303f43002c0308c003
noncomputable def c342t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196861) c342tl c342tr
noncomputable def c342S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x330ccc00), c342t⟩
theorem c342tl_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tl.values = true := by
  decide +kernel
theorem c342tr_closed : every (GhostNGram.checkLocal c342M c342S 2) c342tr.values = true := by
  decide +kernel
theorem c342t_closed : every (GhostNGram.checkLocal c342M c342S 2) c342t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196861) c342tl c342tr (by decide +kernel) c342tl_closed c342tr_closed
noncomputable def c342 : VerifiedNonhalting4 := ⟨c342M,
  GhostNGram.check_neverHalts c342M c342S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c342t_closed)⟩
noncomputable def c343M : Machine 4 := unpackMachine4 23140744817
noncomputable def c343t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff0f8303030bcfd3008c3e03f43c100f40f000c3c300304cfd
noncomputable def c343S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c343t⟩
theorem c343t_closed : every (GhostNGram.checkLocal c343M c343S 1) c343t.values = true := by
  decide +kernel
noncomputable def c343 : VerifiedNonhalting4 := ⟨c343M,
  GhostNGram.check_neverHalts c343M c343S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c343t_closed)⟩
noncomputable def c344M : Machine 4 := unpackMachine4 23150344817
noncomputable def c344tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc008003df00f400fd00304f0c1000c3c030003c003c1
noncomputable def c344tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f00c0c003ff00fc0cfe00308f0c20c0f8f003
noncomputable def c344t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c344tl c344tr
noncomputable def c344S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0x3c3f00), c344t⟩
theorem c344tl_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tl.values = true := by
  decide +kernel
theorem c344tr_closed : every (GhostNGram.checkLocal c344M c344S 2) c344tr.values = true := by
  decide +kernel
theorem c344t_closed : every (GhostNGram.checkLocal c344M c344S 2) c344t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c344tl c344tr (by decide +kernel) c344tl_closed c344tr_closed
noncomputable def c344 : VerifiedNonhalting4 := ⟨c344M,
  GhostNGram.check_neverHalts c344M c344S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c344t_closed)⟩
noncomputable def c345M : Machine 4 := unpackMachine4 23169544817
noncomputable def c345t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f030830300f40300304c02
noncomputable def c345S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c345t⟩
theorem c345t_closed : every (GhostNGram.checkLocal c345M c345S 1) c345t.values = true := by
  decide +kernel
noncomputable def c345 : VerifiedNonhalting4 := ⟨c345M,
  GhostNGram.check_neverHalts c345M c345S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c345t_closed)⟩
noncomputable def c346M : Machine 4 := unpackMachine4 23425544817
noncomputable def c346t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc0c233083030cf4c0200c00c100f4f02
noncomputable def c346S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c346t⟩
theorem c346t_closed : every (GhostNGram.checkLocal c346M c346S 1) c346t.values = true := by
  decide +kernel
noncomputable def c346 : VerifiedNonhalting4 := ⟨c346M,
  GhostNGram.check_neverHalts c346M c346S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c346t_closed)⟩
noncomputable def c347M : Machine 4 := unpackMachine4 23489544817
noncomputable def c347t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfccc23c080c20c0c03d0cf430100c00010304c02
noncomputable def c347S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c347t⟩
theorem c347t_closed : every (GhostNGram.checkLocal c347M c347S 1) c347t.values = true := by
  decide +kernel
noncomputable def c347 : VerifiedNonhalting4 := ⟨c347M,
  GhostNGram.check_neverHalts c347M c347S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c347t_closed)⟩
noncomputable def c348M : Machine 4 := unpackMachine4 23758344817
noncomputable def c348t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccff03f0cfc3333308cce00fcf020ff4c0200f403033c00c10cf40c2
noncomputable def c348S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c348t⟩
theorem c348t_closed : every (GhostNGram.checkLocal c348M c348S 1) c348t.values = true := by
  decide +kernel
noncomputable def c348 : VerifiedNonhalting4 := ⟨c348M,
  GhostNGram.check_neverHalts c348M c348S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c348t_closed)⟩
noncomputable def c349M : Machine 4 := unpackMachine4 23790344817
noncomputable def c349t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff0fc0c233f833300f43fd00c0cf00304c02
noncomputable def c349S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c349t⟩
theorem c349t_closed : every (GhostNGram.checkLocal c349M c349S 1) c349t.values = true := by
  decide +kernel
noncomputable def c349 : VerifiedNonhalting4 := ⟨c349M,
  GhostNGram.check_neverHalts c349M c349S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c349t_closed)⟩
noncomputable def c350M : Machine 4 := unpackMachine4 23809544817
noncomputable def c350tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x308c33d0c00b30020f304003d000c000c10c304c03d
noncomputable def c350tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33f000fcc03f00cff3cc2cc3080cc20f3080333
noncomputable def c350t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c350tl c350tr
noncomputable def c350S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c350t⟩
theorem c350tl_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tl.values = true := by
  decide +kernel
theorem c350tr_closed : every (GhostNGram.checkLocal c350M c350S 2) c350tr.values = true := by
  decide +kernel
theorem c350t_closed : every (GhostNGram.checkLocal c350M c350S 2) c350t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c350tl c350tr (by decide +kernel) c350tl_closed c350tr_closed
noncomputable def c350 : VerifiedNonhalting4 := ⟨c350M,
  GhostNGram.check_neverHalts c350M c350S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c350t_closed)⟩
noncomputable def c351M : Machine 4 := unpackMachine4 24068744817
noncomputable def c351tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30400c10c3040cf0000c0c030303c0ccf0
noncomputable def c351tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333f4c0fd033f4c03d0cf0733c1000f400fd
noncomputable def c351tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 961) c351tll c351tlr
noncomputable def c351tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30cfcc03f00cfc03330cc3b330e000fc300e0f30b3cc2cc30b30020030830c20330b300e
noncomputable def c351t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c351tl c351tr
noncomputable def c351S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c351t⟩
theorem c351tll_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tll.values = true := by
  decide +kernel
theorem c351tlr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tlr.values = true := by
  decide +kernel
theorem c351tl_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 961) c351tll c351tlr (by decide +kernel) c351tll_closed c351tlr_closed
theorem c351tr_closed : every (GhostNGram.checkLocal c351M c351S 2) c351tr.values = true := by
  decide +kernel
theorem c351t_closed : every (GhostNGram.checkLocal c351M c351S 2) c351t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c351tl c351tr (by decide +kernel) c351tl_closed c351tr_closed
noncomputable def c351 : VerifiedNonhalting4 := ⟨c351M,
  GhostNGram.check_neverHalts c351M c351S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c351t_closed)⟩
noncomputable def c352M : Machine 4 := unpackMachine4 24078344817
noncomputable def c352tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfc20308cc230080fd0ff4f0200f40c10f04cf000c00f03fc033d
noncomputable def c352tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0cfc03fc0ff33fc3cc333ccccfce3c38ccec0cf3f3
noncomputable def c352t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c352tl c352tr
noncomputable def c352S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c352t⟩
theorem c352tl_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tl.values = true := by
  decide +kernel
theorem c352tr_closed : every (GhostNGram.checkLocal c352M c352S 1) c352tr.values = true := by
  decide +kernel
theorem c352t_closed : every (GhostNGram.checkLocal c352M c352S 1) c352t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c352tl c352tr (by decide +kernel) c352tl_closed c352tr_closed
noncomputable def c352 : VerifiedNonhalting4 := ⟨c352M,
  GhostNGram.check_neverHalts c352M c352S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c352t_closed)⟩
noncomputable def c353M : Machine 4 := unpackMachine4 24103944817
noncomputable def c353tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17b90006ec5000916256348bd80d193122f60a464c400031232010000000060000045891800000000c804002000058d
noncomputable def c353tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11668b369800000d1612dcba0002868047d22cee5012e68d3b1404bd234ec5011e68b3b940458000302
noncomputable def c353tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1630208609989) c353tll c353tlr
noncomputable def c353trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25fa0a4694b72e8000a5225fa03469480024691bbe00091665eb88fe80d1a3223fa0a468c88bd829164a
noncomputable def c353trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x12f48d23dc04b9a348f7011f48d23dd7b900148f7000068b120c00200068af011748b33bc0479a348f7
noncomputable def c353tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 610868190) c353trl c353trr
noncomputable def c353t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18742431142) c353tl c353tr
noncomputable def c353S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x291a1a3400280a44068d22c345916240030000), (unpackWindows 7 3 5 0x45ec04baf72011e022c0020000), c353t⟩
theorem c353tll_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tll.values = true := by
  decide +kernel
theorem c353tlr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tlr.values = true := by
  decide +kernel
theorem c353tl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1630208609989) c353tll c353tlr (by decide +kernel) c353tll_closed c353tlr_closed
theorem c353trl_closed : every (GhostNGram.checkLocal c353M c353S 2) c353trl.values = true := by
  decide +kernel
theorem c353trr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353trr.values = true := by
  decide +kernel
theorem c353tr_closed : every (GhostNGram.checkLocal c353M c353S 2) c353tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 610868190) c353trl c353trr (by decide +kernel) c353trl_closed c353trr_closed
theorem c353t_closed : every (GhostNGram.checkLocal c353M c353S 2) c353t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18742431142) c353tl c353tr (by decide +kernel) c353tl_closed c353tr_closed
noncomputable def c353 : VerifiedNonhalting4 := ⟨c353M,
  GhostNGram.check_neverHalts c353M c353S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c353t_closed)⟩
noncomputable def c354M : Machine 4 := unpackMachine4 24107144817
noncomputable def c354tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf02fc080fd300bc020f0403d00c00f0030433d
noncomputable def c354tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfc03f30fc33f3cf80fe330bcc230f8333
noncomputable def c354t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c354tl c354tr
noncomputable def c354S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c354t⟩
theorem c354tl_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tl.values = true := by
  decide +kernel
theorem c354tr_closed : every (GhostNGram.checkLocal c354M c354S 1) c354tr.values = true := by
  decide +kernel
theorem c354t_closed : every (GhostNGram.checkLocal c354M c354S 1) c354t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c354tl c354tr (by decide +kernel) c354tl_closed c354tr_closed
noncomputable def c354 : VerifiedNonhalting4 := ⟨c354M,
  GhostNGram.check_neverHalts c354M c354S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c354t_closed)⟩
noncomputable def c355M : Machine 4 := unpackMachine4 24129544817
noncomputable def c355t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfc0c233083330cf4c0200c00c100f4f02
noncomputable def c355S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c355t⟩
theorem c355t_closed : every (GhostNGram.checkLocal c355M c355S 1) c355t.values = true := by
  decide +kernel
noncomputable def c355 : VerifiedNonhalting4 := ⟨c355M,
  GhostNGram.check_neverHalts c355M c355S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c355t_closed)⟩
noncomputable def c356M : Machine 4 := unpackMachine4 24385545097
noncomputable def c356t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fccc300fc0c33008c03c30c03dc304cc1c0f0030c0c003c030703d
noncomputable def c356S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c356t⟩
theorem c356t_closed : every (GhostNGram.checkLocal c356M c356S 1) c356t.values = true := by
  decide +kernel
noncomputable def c356 : VerifiedNonhalting4 := ⟨c356M,
  GhostNGram.check_neverHalts c356M c356S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c356t_closed)⟩
noncomputable def c357M : Machine 4 := unpackMachine4 24705544817
noncomputable def c357t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcf0233080c300f433d00c03300304c02
noncomputable def c357S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c357t⟩
theorem c357t_closed : every (GhostNGram.checkLocal c357M c357S 1) c357t.values = true := by
  decide +kernel
noncomputable def c357 : VerifiedNonhalting4 := ⟨c357M,
  GhostNGram.check_neverHalts c357M c357S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c357t_closed)⟩
noncomputable def c358M : Machine 4 := unpackMachine4 24769544817
noncomputable def c358t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30080c303040300c0403d
noncomputable def c358S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c358t⟩
theorem c358t_closed : every (GhostNGram.checkLocal c358M c358S 1) c358t.values = true := by
  decide +kernel
noncomputable def c358 : VerifiedNonhalting4 := ⟨c358M,
  GhostNGram.check_neverHalts c358M c358S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c358t_closed)⟩
noncomputable def c359M : Machine 4 := unpackMachine4 25025544837
noncomputable def c359tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c13307c0c00c303030300c1
noncomputable def c359tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f3c0f4c0203cccf3
noncomputable def c359t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c359tl c359tr
noncomputable def c359S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c359t⟩
theorem c359tl_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tl.values = true := by
  decide +kernel
theorem c359tr_closed : every (GhostNGram.checkLocal c359M c359S 1) c359tr.values = true := by
  decide +kernel
theorem c359t_closed : every (GhostNGram.checkLocal c359M c359S 1) c359t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c359tl c359tr (by decide +kernel) c359tl_closed c359tr_closed
noncomputable def c359 : VerifiedNonhalting4 := ⟨c359M,
  GhostNGram.check_neverHalts c359M c359S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c359t_closed)⟩
noncomputable def c360M : Machine 4 := unpackMachine4 25124744817
noncomputable def c360tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f430fd3c3f4003d000c3f03000304303d
noncomputable def c360tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc003f0c0fc00f33c008f03efc0f803f3
noncomputable def c360t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c360tl c360tr
noncomputable def c360S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c360t⟩
theorem c360tl_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tl.values = true := by
  decide +kernel
theorem c360tr_closed : every (GhostNGram.checkLocal c360M c360S 2) c360tr.values = true := by
  decide +kernel
theorem c360t_closed : every (GhostNGram.checkLocal c360M c360S 2) c360t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c360tl c360tr (by decide +kernel) c360tl_closed c360tr_closed
noncomputable def c360 : VerifiedNonhalting4 := ⟨c360M,
  GhostNGram.check_neverHalts c360M c360S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c360t_closed)⟩
noncomputable def c361M : Machine 4 := unpackMachine4 25156744817
noncomputable def c361tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f7cc100f70c100c30300304cc1
noncomputable def c361tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcf300ff0f3303bc0e03cccf3
noncomputable def c361t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c361tl c361tr
noncomputable def c361S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c361t⟩
theorem c361tl_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tl.values = true := by
  decide +kernel
theorem c361tr_closed : every (GhostNGram.checkLocal c361M c361S 1) c361tr.values = true := by
  decide +kernel
theorem c361t_closed : every (GhostNGram.checkLocal c361M c361S 1) c361t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c361tl c361tr (by decide +kernel) c361tl_closed c361tr_closed
noncomputable def c361 : VerifiedNonhalting4 := ⟨c361M,
  GhostNGram.check_neverHalts c361M c361S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c361t_closed)⟩
noncomputable def c362M : Machine 4 := unpackMachine4 25355144817
noncomputable def c362t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc003f0c338300230038c03300ff40fc1000f403f0000c030f0003070002
noncomputable def c362S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c362t⟩
theorem c362t_closed : every (GhostNGram.checkLocal c362M c362S 2) c362t.values = true := by
  decide +kernel
noncomputable def c362 : VerifiedNonhalting4 := ⟨c362M,
  GhostNGram.check_neverHalts c362M c362S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c362t_closed)⟩
noncomputable def c363M : Machine 4 := unpackMachine4 25383944817
noncomputable def c363tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x275b800eab5bd6e003aad400219ab48d000916ad2348998006ab50000000c80400035632010000000060000019ab180000116ac600002000048d
noncomputable def c363tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b7a800073a4cea0736f1933a800071a011203366b8044b62d9ae9d6f16c6ad6f5bc5b1ab59d6ee6c6ad6f5bb9b1ab5226716c6ad40448000302
noncomputable def c363tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591021152949) c363tll c363tlr
noncomputable def c363trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x899800e6d79d6e0039b5c00245b16a70112073633c044b62d8cf0000d8b564c00200066a74cead8b6f1ab7ab62dbc60000033564c00239b16a7
noncomputable def c363trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadead8b637d33a81cd8dfadea073637d33ab62d8df226716c5b5e75bc5b16d72266e6c5b5e75bb9b16d7bd6ee6c5b5ef5bc5b16d7
noncomputable def c363tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3254377309911) c363trl c363trr
noncomputable def c363t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987822734278) c363tl c363tr
noncomputable def c363S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x22d8b9b1001cd8b40e680cd8b5666ac0030000), (unpackWindows 8 3 5 0xbd6f3adeb7aa675226602240020000), c363t⟩
theorem c363tll_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tll.values = true := by
  decide +kernel
theorem c363tlr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tlr.values = true := by
  decide +kernel
theorem c363tl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591021152949) c363tll c363tlr (by decide +kernel) c363tll_closed c363tlr_closed
theorem c363trl_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trl.values = true := by
  decide +kernel
theorem c363trr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363trr.values = true := by
  decide +kernel
theorem c363tr_closed : every (GhostNGram.checkLocal c363M c363S 2) c363tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3254377309911) c363trl c363trr (by decide +kernel) c363trl_closed c363trr_closed
theorem c363t_closed : every (GhostNGram.checkLocal c363M c363S 2) c363t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987822734278) c363tl c363tr (by decide +kernel) c363tl_closed c363tr_closed
noncomputable def c363 : VerifiedNonhalting4 := ⟨c363M,
  GhostNGram.check_neverHalts c363M c363S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c363t_closed)⟩
noncomputable def c364M : Machine 4 := unpackMachine4 25387144817
noncomputable def c364tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3f8c3e300bc02f0f803d03f40c100c03f00f043fd
noncomputable def c364tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0fc3f3fff80f300fc0ff
noncomputable def c364t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c364tl c364tr
noncomputable def c364S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c364t⟩
theorem c364tl_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tl.values = true := by
  decide +kernel
theorem c364tr_closed : every (GhostNGram.checkLocal c364M c364S 1) c364tr.values = true := by
  decide +kernel
theorem c364t_closed : every (GhostNGram.checkLocal c364M c364S 1) c364t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c364tl c364tr (by decide +kernel) c364tl_closed c364tr_closed
noncomputable def c364 : VerifiedNonhalting4 := ⟨c364M,
  GhostNGram.check_neverHalts c364M c364S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c364t_closed)⟩
noncomputable def c365M : Machine 4 := unpackMachine4 25390344817
noncomputable def c365tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff83ffe03ff430020c3f80fc1000f40ff0000c003f00030403fd
noncomputable def c365tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fff3fffc33ff3cffc0fff0c3fcf0ff03fcc003f3c0fc03ff
noncomputable def c365t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c365tl c365tr
noncomputable def c365S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c365t⟩
theorem c365tl_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tl.values = true := by
  decide +kernel
theorem c365tr_closed : every (GhostNGram.checkLocal c365M c365S 2) c365tr.values = true := by
  decide +kernel
theorem c365t_closed : every (GhostNGram.checkLocal c365M c365S 2) c365t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c365tl c365tr (by decide +kernel) c365tl_closed c365tr_closed
noncomputable def c365 : VerifiedNonhalting4 := ⟨c365M,
  GhostNGram.check_neverHalts c365M c365S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c365t_closed)⟩
noncomputable def c366M : Machine 4 := unpackMachine4 25444744817
noncomputable def c366t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf300fcc3ef3f4c02f0f803d03f40c100c3c300f04cfd
noncomputable def c366S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c366t⟩
theorem c366t_closed : every (GhostNGram.checkLocal c366M c366S 1) c366t.values = true := by
  decide +kernel
noncomputable def c366 : VerifiedNonhalting4 := ⟨c366M,
  GhostNGram.check_neverHalts c366M c366S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c366t_closed)⟩
noncomputable def c367M : Machine 4 := unpackMachine4 2318664817
noncomputable def c367tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc30403d33f7cf000c3c3033c00c1
noncomputable def c367tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0ccc32cff4ffdfff7c0e
noncomputable def c367t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c367tl c367tr
noncomputable def c367S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c367t⟩
theorem c367tl_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tl.values = true := by
  decide +kernel
theorem c367tr_closed : every (GhostNGram.checkLocal c367M c367S 1) c367tr.values = true := by
  decide +kernel
theorem c367t_closed : every (GhostNGram.checkLocal c367M c367S 1) c367t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c367tl c367tr (by decide +kernel) c367tl_closed c367tr_closed
noncomputable def c367 : VerifiedNonhalting4 := ⟨c367M,
  GhostNGram.check_neverHalts c367M c367S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c367t_closed)⟩
noncomputable def c368M : Machine 4 := unpackMachine4 3598664817
noncomputable def c368tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70c100f4cfdf3c000100c3c3033c00c1
noncomputable def c368tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0ccc32cff4ffdfff7c0e
noncomputable def c368t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c368tl c368tr
noncomputable def c368S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c368t⟩
theorem c368tl_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tl.values = true := by
  decide +kernel
theorem c368tr_closed : every (GhostNGram.checkLocal c368M c368S 1) c368tr.values = true := by
  decide +kernel
theorem c368t_closed : every (GhostNGram.checkLocal c368M c368S 1) c368t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c368tl c368tr (by decide +kernel) c368tl_closed c368tr_closed
noncomputable def c368 : VerifiedNonhalting4 := ⟨c368M,
  GhostNGram.check_neverHalts c368M c368S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c368t_closed)⟩
noncomputable def c369M : Machine 4 := unpackMachine4 4878664817
noncomputable def c369tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd00f40fdc3f7cf00307c3000c0c3033c30c1
noncomputable def c369tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03fc0e333bcce00c8c32cff4ffdfff4c0e
noncomputable def c369t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c369tl c369tr
noncomputable def c369S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c369t⟩
theorem c369tl_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tl.values = true := by
  decide +kernel
theorem c369tr_closed : every (GhostNGram.checkLocal c369M c369S 1) c369tr.values = true := by
  decide +kernel
theorem c369t_closed : every (GhostNGram.checkLocal c369M c369S 1) c369t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c369tl c369tr (by decide +kernel) c369tl_closed c369tr_closed
noncomputable def c369 : VerifiedNonhalting4 := ⟨c369M,
  GhostNGram.check_neverHalts c369M c369S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c369t_closed)⟩
noncomputable def c370M : Machine 4 := unpackMachine4 6158664817
noncomputable def c370tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf40fd3f043c1cf07fc10304cf0f3c00f000c3c30c3c30c1
noncomputable def c370tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cf00ff33bc0e333803330c8ffdfff43fd33f7cfdcff4c0e
noncomputable def c370t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c370tl c370tr
noncomputable def c370S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c370t⟩
theorem c370tl_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tl.values = true := by
  decide +kernel
theorem c370tr_closed : every (GhostNGram.checkLocal c370M c370S 1) c370tr.values = true := by
  decide +kernel
theorem c370t_closed : every (GhostNGram.checkLocal c370M c370S 1) c370t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c370tl c370tr (by decide +kernel) c370tl_closed c370tr_closed
noncomputable def c370 : VerifiedNonhalting4 := ⟨c370M,
  GhostNGram.check_neverHalts c370M c370S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c370t_closed)⟩
noncomputable def c371M : Machine 4 := unpackMachine4 8718664817
noncomputable def c371tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f403d03f4cfd33c3cf000c0c30f0c00c1
noncomputable def c371tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bccec0ccc0e3ff7ffd30cbc0e
noncomputable def c371t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c371tl c371tr
noncomputable def c371S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c371t⟩
theorem c371tl_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tl.values = true := by
  decide +kernel
theorem c371tr_closed : every (GhostNGram.checkLocal c371M c371S 1) c371tr.values = true := by
  decide +kernel
theorem c371t_closed : every (GhostNGram.checkLocal c371M c371S 1) c371t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c371tl c371tr (by decide +kernel) c371tl_closed c371tr_closed
noncomputable def c371 : VerifiedNonhalting4 := ⟨c371M,
  GhostNGram.check_neverHalts c371M c371S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c371t_closed)⟩
noncomputable def c372M : Machine 4 := unpackMachine4 9998664817
noncomputable def c372tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30c100f4c01f0040c1f3c000100c3c3033c3001
noncomputable def c372tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03fc0e333bcce3ff7ffdf3f43fdcff4c32
noncomputable def c372t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c372tl c372tr
noncomputable def c372S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c372t⟩
theorem c372tl_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tl.values = true := by
  decide +kernel
theorem c372tr_closed : every (GhostNGram.checkLocal c372M c372S 1) c372tr.values = true := by
  decide +kernel
theorem c372t_closed : every (GhostNGram.checkLocal c372M c372S 1) c372t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c372tl c372tr (by decide +kernel) c372tl_closed c372tr_closed
noncomputable def c372 : VerifiedNonhalting4 := ⟨c372M,
  GhostNGram.check_neverHalts c372M c372S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c372t_closed)⟩
noncomputable def c373M : Machine 4 := unpackMachine4 11278664817
noncomputable def c373tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd00f4cfdf3f7cf000c3c3033c00c1
noncomputable def c373tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03fccec0cfc0efff4c32f0c8cce
noncomputable def c373t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c373tl c373tr
noncomputable def c373S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c373t⟩
theorem c373tl_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tl.values = true := by
  decide +kernel
theorem c373tr_closed : every (GhostNGram.checkLocal c373M c373S 1) c373tr.values = true := by
  decide +kernel
theorem c373t_closed : every (GhostNGram.checkLocal c373M c373S 1) c373t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c373tl c373tr (by decide +kernel) c373tl_closed c373tr_closed
noncomputable def c373 : VerifiedNonhalting4 := ⟨c373M,
  GhostNGram.check_neverHalts c373M c373S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c373t_closed)⟩
noncomputable def c374M : Machine 4 := unpackMachine4 15118664817
noncomputable def c374tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd33f70c100f40fd33c3cf000c0c30f0c00c1
noncomputable def c374tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c0ffc0e333bccefff4c320ff73fd3ff4c0e
noncomputable def c374t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c374tl c374tr
noncomputable def c374S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c374t⟩
theorem c374tl_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tl.values = true := by
  decide +kernel
theorem c374tr_closed : every (GhostNGram.checkLocal c374M c374S 1) c374tr.values = true := by
  decide +kernel
theorem c374t_closed : every (GhostNGram.checkLocal c374M c374S 1) c374t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c374tl c374tr (by decide +kernel) c374tl_closed c374tr_closed
noncomputable def c374 : VerifiedNonhalting4 := ⟨c374M,
  GhostNGram.check_neverHalts c374M c374S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c374t_closed)⟩
noncomputable def c375M : Machine 4 := unpackMachine4 16398664817
noncomputable def c375tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d33f4c0103070c1f3c000100c3c3033c3001
noncomputable def c375tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b033fff4c320ff73fd3ff7c0e
noncomputable def c375t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c375tl c375tr
noncomputable def c375S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c375t⟩
theorem c375tl_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tl.values = true := by
  decide +kernel
theorem c375tr_closed : every (GhostNGram.checkLocal c375M c375S 1) c375tr.values = true := by
  decide +kernel
theorem c375t_closed : every (GhostNGram.checkLocal c375M c375S 1) c375t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c375tl c375tr (by decide +kernel) c375tl_closed c375tr_closed
noncomputable def c375 : VerifiedNonhalting4 := ⟨c375M,
  GhostNGram.check_neverHalts c375M c375S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c375t_closed)⟩
noncomputable def c376M : Machine 4 := unpackMachine4 17678664817
noncomputable def c376tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc30403d33f7cf000c3c3033c00c1
noncomputable def c376tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f333bccec0ccc32cff4ffdfff7c0e
noncomputable def c376t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c376tl c376tr
noncomputable def c376S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c376t⟩
theorem c376tl_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tl.values = true := by
  decide +kernel
theorem c376tr_closed : every (GhostNGram.checkLocal c376M c376S 1) c376tr.values = true := by
  decide +kernel
theorem c376t_closed : every (GhostNGram.checkLocal c376M c376S 1) c376t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c376tl c376tr (by decide +kernel) c376tl_closed c376tr_closed
noncomputable def c376 : VerifiedNonhalting4 := ⟨c376M,
  GhostNGram.check_neverHalts c376M c376S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c376t_closed)⟩
noncomputable def c377M : Machine 4 := unpackMachine4 21518664817
noncomputable def c377tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f403d33f7cf000c3c3033c00c1
noncomputable def c377tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffccec0cfc0e3ff7ffd30c8cce
noncomputable def c377t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c377tl c377tr
noncomputable def c377S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c377t⟩
theorem c377tl_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tl.values = true := by
  decide +kernel
theorem c377tr_closed : every (GhostNGram.checkLocal c377M c377S 1) c377tr.values = true := by
  decide +kernel
theorem c377t_closed : every (GhostNGram.checkLocal c377M c377S 1) c377t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c377tl c377tr (by decide +kernel) c377tl_closed c377tr_closed
noncomputable def c377 : VerifiedNonhalting4 := ⟨c377M,
  GhostNGram.check_neverHalts c377M c377S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c377t_closed)⟩
noncomputable def c378M : Machine 4 := unpackMachine4 22798664817
noncomputable def c378tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d33f4cc1f30403df3c00c100c3c3033c30c1
noncomputable def c378tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b033fff4c320ff73fd3ff7c0e
noncomputable def c378t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c378tl c378tr
noncomputable def c378S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c378t⟩
theorem c378tl_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tl.values = true := by
  decide +kernel
theorem c378tr_closed : every (GhostNGram.checkLocal c378M c378S 1) c378tr.values = true := by
  decide +kernel
theorem c378t_closed : every (GhostNGram.checkLocal c378M c378S 1) c378t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c378tl c378tr (by decide +kernel) c378tl_closed c378tr_closed
noncomputable def c378 : VerifiedNonhalting4 := ⟨c378M,
  GhostNGram.check_neverHalts c378M c378S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c378t_closed)⟩
noncomputable def c379M : Machine 4 := unpackMachine4 3790664817
noncomputable def c379tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03f70fd33f70c100c3c30030403d
noncomputable def c379tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3ccf3303bc0ec0cfcf3
noncomputable def c379t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c379tl c379tr
noncomputable def c379S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c379t⟩
theorem c379tl_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tl.values = true := by
  decide +kernel
theorem c379tr_closed : every (GhostNGram.checkLocal c379M c379S 1) c379tr.values = true := by
  decide +kernel
theorem c379t_closed : every (GhostNGram.checkLocal c379M c379S 1) c379t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c379tl c379tr (by decide +kernel) c379tl_closed c379tr_closed
noncomputable def c379 : VerifiedNonhalting4 := ⟨c379M,
  GhostNGram.check_neverHalts c379M c379S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c379t_closed)⟩
noncomputable def c380M : Machine 4 := unpackMachine4 5070664817
noncomputable def c380tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc8c32c3f4cfdf3f70c100f7c3000c0c3003040fd
noncomputable def c380tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3c00f0f3f3cfc0cccf3f0380cec33bcf3
noncomputable def c380t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c380tl c380tr
noncomputable def c380S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c380t⟩
theorem c380tl_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tl.values = true := by
  decide +kernel
theorem c380tr_closed : every (GhostNGram.checkLocal c380M c380S 1) c380tr.values = true := by
  decide +kernel
theorem c380t_closed : every (GhostNGram.checkLocal c380M c380S 1) c380t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c380tl c380tr (by decide +kernel) c380tl_closed c380tr_closed
noncomputable def c380 : VerifiedNonhalting4 := ⟨c380M,
  GhostNGram.check_neverHalts c380M c380S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c380t_closed)⟩
noncomputable def c381M : Machine 4 := unpackMachine4 16590664817
noncomputable def c381t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3cf03333cc3ff30c8cfdf3f40c100c3c3000f7c0e
noncomputable def c381S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c381t⟩
theorem c381t_closed : every (GhostNGram.checkLocal c381M c381S 1) c381t.values = true := by
  decide +kernel
noncomputable def c381 : VerifiedNonhalting4 := ⟨c381M,
  GhostNGram.check_neverHalts c381M c381S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c381t_closed)⟩
noncomputable def c382M : Machine 4 := unpackMachine4 17870664817
noncomputable def c382tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0e33f7cfd30cb0c100c3c30030403d
noncomputable def c382tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3fffcf3f33b03333cf03f
noncomputable def c382t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c382tl c382tr
noncomputable def c382S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c382t⟩
theorem c382tl_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tl.values = true := by
  decide +kernel
theorem c382tr_closed : every (GhostNGram.checkLocal c382M c382S 1) c382tr.values = true := by
  decide +kernel
theorem c382t_closed : every (GhostNGram.checkLocal c382M c382S 1) c382t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c382tl c382tr (by decide +kernel) c382tl_closed c382tr_closed
noncomputable def c382 : VerifiedNonhalting4 := ⟨c382M,
  GhostNGram.check_neverHalts c382M c382S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c382t_closed)⟩
noncomputable def c383M : Machine 4 := unpackMachine4 22990664817
noncomputable def c383tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc1f3043c1cf070c100c3c300304cc1
noncomputable def c383tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fd00f703d03f4cfd
noncomputable def c383tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c383tll c383tlr
noncomputable def c383trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3bcce3f3bc0efff4c323038cce
noncomputable def c383trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff33cfcf3c0fc3ff
noncomputable def c383tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c383trl c383trr
noncomputable def c383t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c383tl c383tr
noncomputable def c383S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c383t⟩
theorem c383tll_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tll.values = true := by
  decide +kernel
theorem c383tlr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tlr.values = true := by
  decide +kernel
theorem c383tl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c383tll c383tlr (by decide +kernel) c383tll_closed c383tlr_closed
theorem c383trl_closed : every (GhostNGram.checkLocal c383M c383S 1) c383trl.values = true := by
  decide +kernel
theorem c383trr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383trr.values = true := by
  decide +kernel
theorem c383tr_closed : every (GhostNGram.checkLocal c383M c383S 1) c383tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c383trl c383trr (by decide +kernel) c383trl_closed c383trr_closed
theorem c383t_closed : every (GhostNGram.checkLocal c383M c383S 1) c383t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c383tl c383tr (by decide +kernel) c383tl_closed c383tr_closed
noncomputable def c383 : VerifiedNonhalting4 := ⟨c383M,
  GhostNGram.check_neverHalts c383M c383S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c383t_closed)⟩
noncomputable def c384M : Machine 4 := unpackMachine4 1045064897
noncomputable def c384tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c100f4c0c0c300c133c03f000c3c3003c000c
noncomputable def c384tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf30fccfce00cf033303bc0e33f43fd30c8cce
noncomputable def c384t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c384tl c384tr
noncomputable def c384S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c384t⟩
theorem c384tl_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tl.values = true := by
  decide +kernel
theorem c384tr_closed : every (GhostNGram.checkLocal c384M c384S 1) c384tr.values = true := by
  decide +kernel
theorem c384t_closed : every (GhostNGram.checkLocal c384M c384S 1) c384t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c384tl c384tr (by decide +kernel) c384tl_closed c384tr_closed
noncomputable def c384 : VerifiedNonhalting4 := ⟨c384M,
  GhostNGram.check_neverHalts c384M c384S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c384t_closed)⟩
noncomputable def c385M : Machine 4 := unpackMachine4 1301064997
noncomputable def c385t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33f4c32f0380c100c3c30303003d
noncomputable def c385S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c385t⟩
theorem c385t_closed : every (GhostNGram.checkLocal c385M c385S 1) c385t.values = true := by
  decide +kernel
noncomputable def c385 : VerifiedNonhalting4 := ⟨c385M,
  GhostNGram.check_neverHalts c385M c385S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c385t_closed)⟩
noncomputable def c386M : Machine 4 := unpackMachine4 2581064997
noncomputable def c386t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfd30cbc0e00040c100c3c30303003d
noncomputable def c386S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c386t⟩
theorem c386t_closed : every (GhostNGram.checkLocal c386M c386S 1) c386t.values = true := by
  decide +kernel
noncomputable def c386 : VerifiedNonhalting4 := ⟨c386M,
  GhostNGram.check_neverHalts c386M c386S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c386t_closed)⟩
noncomputable def c387M : Machine 4 := unpackMachine4 7701064997
noncomputable def c387t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf33f4c32f0380c100c3c30303003d
noncomputable def c387S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c387t⟩
theorem c387t_closed : every (GhostNGram.checkLocal c387M c387S 1) c387t.values = true := by
  decide +kernel
noncomputable def c387 : VerifiedNonhalting4 := ⟨c387M,
  GhostNGram.check_neverHalts c387M c387S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c387t_closed)⟩
noncomputable def c388M : Machine 4 := unpackMachine4 8981064997
noncomputable def c388t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfd30cbc0e00040c100c3c30303003d
noncomputable def c388S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c388t⟩
theorem c388t_closed : every (GhostNGram.checkLocal c388M c388S 1) c388t.values = true := by
  decide +kernel
noncomputable def c388 : VerifiedNonhalting4 := ⟨c388M,
  GhostNGram.check_neverHalts c388M c388S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c388t_closed)⟩
noncomputable def c389M : Machine 4 := unpackMachine4 15381064997
noncomputable def c389t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f30c803d33f7c0e03070013004c0c00c3c3000070c1
noncomputable def c389S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c389t⟩
theorem c389t_closed : every (GhostNGram.checkLocal c389M c389S 1) c389t.values = true := by
  decide +kernel
noncomputable def c389 : VerifiedNonhalting4 := ⟨c389M,
  GhostNGram.check_neverHalts c389M c389S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c389t_closed)⟩
noncomputable def c390M : Machine 4 := unpackMachine4 16661064997
noncomputable def c390t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f4c32f0380c100c3c30303003d
noncomputable def c390S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c390t⟩
theorem c390t_closed : every (GhostNGram.checkLocal c390M c390S 1) c390t.values = true := by
  decide +kernel
noncomputable def c390 : VerifiedNonhalting4 := ⟨c390M,
  GhostNGram.check_neverHalts c390M c390S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c390t_closed)⟩
noncomputable def c391M : Machine 4 := unpackMachine4 21781064997
noncomputable def c391t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f4c32f0380c100c3c30303003d
noncomputable def c391S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c391t⟩
theorem c391t_closed : every (GhostNGram.checkLocal c391M c391S 1) c391t.values = true := by
  decide +kernel
noncomputable def c391 : VerifiedNonhalting4 := ⟨c391M,
  GhostNGram.check_neverHalts c391M c391S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c391t_closed)⟩
noncomputable def c392M : Machine 4 := unpackMachine4 23061064997
noncomputable def c392t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3203cbc0e030403d00c3c303030cfd
noncomputable def c392S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c392t⟩
theorem c392t_closed : every (GhostNGram.checkLocal c392M c392S 1) c392t.values = true := by
  decide +kernel
noncomputable def c392 : VerifiedNonhalting4 := ⟨c392M,
  GhostNGram.check_neverHalts c392M c392S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c392t_closed)⟩
noncomputable def c393M : Machine 4 := unpackMachine4 2581065197
noncomputable def c393t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf33f4c32f0380c100c3c3030f003d
noncomputable def c393S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c393t⟩
theorem c393t_closed : every (GhostNGram.checkLocal c393M c393S 1) c393t.values = true := by
  decide +kernel
noncomputable def c393 : VerifiedNonhalting4 := ⟨c393M,
  GhostNGram.check_neverHalts c393M c393S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c393t_closed)⟩
noncomputable def c394M : Machine 4 := unpackMachine4 3861065197
noncomputable def c394t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cc32003bc0e030403d00c3c3030f0cfd
noncomputable def c394S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c394t⟩
theorem c394t_closed : every (GhostNGram.checkLocal c394M c394S 1) c394t.values = true := by
  decide +kernel
noncomputable def c394 : VerifiedNonhalting4 := ⟨c394M,
  GhostNGram.check_neverHalts c394M c394S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c394t_closed)⟩
noncomputable def c395M : Machine 4 := unpackMachine4 8981065197
noncomputable def c395t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33ccfd30cbc0e0c040c100c3c3030f003d
noncomputable def c395S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c395t⟩
theorem c395t_closed : every (GhostNGram.checkLocal c395M c395S 1) c395t.values = true := by
  decide +kernel
noncomputable def c395 : VerifiedNonhalting4 := ⟨c395M,
  GhostNGram.check_neverHalts c395M c395S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c395t_closed)⟩
noncomputable def c396M : Machine 4 := unpackMachine4 14101065197
noncomputable def c396t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33f4c32f0380c100c3c3030f003d
noncomputable def c396S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c396t⟩
theorem c396t_closed : every (GhostNGram.checkLocal c396M c396S 1) c396t.values = true := by
  decide +kernel
noncomputable def c396 : VerifiedNonhalting4 := ⟨c396M,
  GhostNGram.check_neverHalts c396M c396S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c396t_closed)⟩
noncomputable def c397M : Machine 4 := unpackMachine4 15381065197
noncomputable def c397t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3fc0ff33ffc32f3f4c32f03bc3d00f4c3df0f0030f0c0c3c0304cfd
noncomputable def c397S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c397t⟩
theorem c397t_closed : every (GhostNGram.checkLocal c397M c397S 1) c397t.values = true := by
  decide +kernel
noncomputable def c397 : VerifiedNonhalting4 := ⟨c397M,
  GhostNGram.check_neverHalts c397M c397S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c397t_closed)⟩
noncomputable def c398M : Machine 4 := unpackMachine4 23061065197
noncomputable def c398t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3f233f4c32f038ffc0304c3c00c3c3033f003d
noncomputable def c398S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c398t⟩
theorem c398t_closed : every (GhostNGram.checkLocal c398M c398S 1) c398t.values = true := by
  decide +kernel
noncomputable def c398 : VerifiedNonhalting4 := ⟨c398M,
  GhostNGram.check_neverHalts c398M c398S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c398t_closed)⟩
noncomputable def c399M : Machine 4 := unpackMachine4 6174664817
noncomputable def c399tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff43c100f40fd33c03f000c3c3003c00c1
noncomputable def c399tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f0c3c0f30fcc00f3f38033303bc0e333b033
noncomputable def c399t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c399tl c399tr
noncomputable def c399S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c399t⟩
theorem c399tl_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tl.values = true := by
  decide +kernel
theorem c399tr_closed : every (GhostNGram.checkLocal c399M c399S 1) c399tr.values = true := by
  decide +kernel
theorem c399t_closed : every (GhostNGram.checkLocal c399M c399S 1) c399t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c399tl c399tr (by decide +kernel) c399tl_closed c399tr_closed
noncomputable def c399 : VerifiedNonhalting4 := ⟨c399M,
  GhostNGram.check_neverHalts c399M c399S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c399t_closed)⟩
noncomputable def c400M : Machine 4 := unpackMachine4 7710664977
noncomputable def c400t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f303803230cbc0e03f40c100f7c3000c0c300030cfd
noncomputable def c400S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c400t⟩
theorem c400t_closed : every (GhostNGram.checkLocal c400M c400S 1) c400t.values = true := by
  decide +kernel
noncomputable def c400 : VerifiedNonhalting4 := ⟨c400M,
  GhostNGram.check_neverHalts c400M c400S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c400t_closed)⟩
noncomputable def c401M : Machine 4 := unpackMachine4 10654664817
noncomputable def c401t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c00ef03800300f4cfd00c3c300304c32
noncomputable def c401S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c401t⟩
theorem c401t_closed : every (GhostNGram.checkLocal c401M c401S 1) c401t.values = true := by
  decide +kernel
noncomputable def c401 : VerifiedNonhalting4 := ⟨c401M,
  GhostNGram.check_neverHalts c401M c401S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c401t_closed)⟩
noncomputable def c402M : Machine 4 := unpackMachine4 11294664817
noncomputable def c402tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43c100f40f000c0c30f0c00c1
noncomputable def c402tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c033003cc0e00c8c32003bc0e
noncomputable def c402t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c402tl c402tr
noncomputable def c402S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c402t⟩
theorem c402tl_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tl.values = true := by
  decide +kernel
theorem c402tr_closed : every (GhostNGram.checkLocal c402M c402S 1) c402tr.values = true := by
  decide +kernel
theorem c402t_closed : every (GhostNGram.checkLocal c402M c402S 1) c402t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c402tl c402tr (by decide +kernel) c402tl_closed c402tr_closed
noncomputable def c402 : VerifiedNonhalting4 := ⟨c402M,
  GhostNGram.check_neverHalts c402M c402S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c402t_closed)⟩
noncomputable def c403M : Machine 4 := unpackMachine4 11934664817
noncomputable def c403t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fc0e000c00f00f4cfd00c3c300304c32
noncomputable def c403S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c403t⟩
theorem c403t_closed : every (GhostNGram.checkLocal c403M c403S 1) c403t.values = true := by
  decide +kernel
noncomputable def c403 : VerifiedNonhalting4 := ⟨c403M,
  GhostNGram.check_neverHalts c403M c403S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c403t_closed)⟩
noncomputable def c404M : Machine 4 := unpackMachine4 12574664817
noncomputable def c404t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0ff038c32303803303f43c100f40f000c3c300304cfd
noncomputable def c404S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c404t⟩
theorem c404t_closed : every (GhostNGram.checkLocal c404M c404S 1) c404t.values = true := by
  decide +kernel
noncomputable def c404 : VerifiedNonhalting4 := ⟨c404M,
  GhostNGram.check_neverHalts c404M c404S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c404t_closed)⟩
noncomputable def c405M : Machine 4 := unpackMachine4 20510664897
noncomputable def c405t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f3038cfd30cbc0e00f40c10f040f000c3c3003300fd
noncomputable def c405S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c405t⟩
theorem c405t_closed : every (GhostNGram.checkLocal c405M c405S 1) c405t.values = true := by
  decide +kernel
noncomputable def c405 : VerifiedNonhalting4 := ⟨c405M,
  GhostNGram.check_neverHalts c405M c405S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c405t_closed)⟩
noncomputable def c406M : Machine 4 := unpackMachine4 20510664977
noncomputable def c406tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd0cf40fd0f040cc030403df030cf0f3c3f3000c3c3003c3f0c
noncomputable def c406tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf3f30fc33ff33bf0e333803ff038cf230383323ff4c323cc8f0e
noncomputable def c406t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c406tl c406tr
noncomputable def c406S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c406t⟩
theorem c406tl_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tl.values = true := by
  decide +kernel
theorem c406tr_closed : every (GhostNGram.checkLocal c406M c406S 1) c406tr.values = true := by
  decide +kernel
theorem c406t_closed : every (GhostNGram.checkLocal c406M c406S 1) c406t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c406tl c406tr (by decide +kernel) c406tl_closed c406tr_closed
noncomputable def c406 : VerifiedNonhalting4 := ⟨c406M,
  GhostNGram.check_neverHalts c406M c406S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c406t_closed)⟩
noncomputable def c407M : Machine 4 := unpackMachine4 20510665097
noncomputable def c407t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33f4c32f0380c100c3c3003f003d
noncomputable def c407S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c407t⟩
theorem c407t_closed : every (GhostNGram.checkLocal c407M c407S 1) c407t.values = true := by
  decide +kernel
noncomputable def c407 : VerifiedNonhalting4 := ⟨c407M,
  GhostNGram.check_neverHalts c407M c407S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c407t_closed)⟩
noncomputable def c408M : Machine 4 := unpackMachine4 23198664817
noncomputable def c408t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30ffc0e033830300f4cfd00c3c300304c32
noncomputable def c408S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c408t⟩
theorem c408t_closed : every (GhostNGram.checkLocal c408M c408S 1) c408t.values = true := by
  decide +kernel
noncomputable def c408 : VerifiedNonhalting4 := ⟨c408M,
  GhostNGram.check_neverHalts c408M c408S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c408t_closed)⟩
noncomputable def c409M : Machine 4 := unpackMachine4 23454664817
noncomputable def c409tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cfd0cff40c3d00304003d0c3f4f3303c3c00c30000c0f0303f0c0fcf0
noncomputable def c409tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f0ccfc030303338fcce0c0fcf30e00338f00e0f0c833323f038f0ce
noncomputable def c409t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c409tl c409tr
noncomputable def c409S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c409t⟩
theorem c409tl_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tl.values = true := by
  decide +kernel
theorem c409tr_closed : every (GhostNGram.checkLocal c409M c409S 2) c409tr.values = true := by
  decide +kernel
theorem c409t_closed : every (GhostNGram.checkLocal c409M c409S 2) c409t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c409tl c409tr (by decide +kernel) c409tl_closed c409tr_closed
noncomputable def c409 : VerifiedNonhalting4 := ⟨c409M,
  GhostNGram.check_neverHalts c409M c409S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c409t_closed)⟩
noncomputable def c410M : Machine 4 := unpackMachine4 23518664817
noncomputable def c410t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c303f0c0c8f00e0033800c1000f40c01000c0f03000c0430fd
noncomputable def c410S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c410t⟩
theorem c410t_closed : every (GhostNGram.checkLocal c410M c410S 2) c410t.values = true := by
  decide +kernel
noncomputable def c410 : VerifiedNonhalting4 := ⟨c410M,
  GhostNGram.check_neverHalts c410M c410S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c410t_closed)⟩
noncomputable def c411M : Machine 4 := unpackMachine4 23646664817
noncomputable def c411tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0c83c320f3f40c3d0c3f433fd00304f0f03f3c0fc30000c0f0303ccc0003d
noncomputable def c411tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3f0ccfc03030000c0c030c0fcf0ce03338f30e3c038fc0e00338fcce
noncomputable def c411t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c411tl c411tr
noncomputable def c411S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 2 3 2 0xc0), c411t⟩
theorem c411tl_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tl.values = true := by
  decide +kernel
theorem c411tr_closed : every (GhostNGram.checkLocal c411M c411S 2) c411tr.values = true := by
  decide +kernel
theorem c411t_closed : every (GhostNGram.checkLocal c411M c411S 2) c411t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c411tl c411tr (by decide +kernel) c411tl_closed c411tr_closed
noncomputable def c411 : VerifiedNonhalting4 := ⟨c411M,
  GhostNGram.check_neverHalts c411M c411S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c411t_closed)⟩
noncomputable def c412M : Machine 4 := unpackMachine4 23838664817
noncomputable def c412tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3f43032300f7c03d0c3f4f0c1fc30400c1000c0f0300c304003d
noncomputable def c412tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303fcc0ff33333cccff333f033803333c03800ce303383333
noncomputable def c412t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c412tl c412tr
noncomputable def c412S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c412t⟩
theorem c412tl_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tl.values = true := by
  decide +kernel
theorem c412tr_closed : every (GhostNGram.checkLocal c412M c412S 2) c412tr.values = true := by
  decide +kernel
theorem c412t_closed : every (GhostNGram.checkLocal c412M c412S 2) c412t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c412tl c412tr (by decide +kernel) c412tl_closed c412tr_closed
noncomputable def c412 : VerifiedNonhalting4 := ⟨c412M,
  GhostNGram.check_neverHalts c412M c412S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c412t_closed)⟩
noncomputable def c413M : Machine 4 := unpackMachine4 24286664817
noncomputable def c413t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30c0fc0cf300338033300fcc30fd0c0c800c1000c0f030000f4f00e
noncomputable def c413S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c413t⟩
theorem c413t_closed : every (GhostNGram.checkLocal c413M c413S 2) c413t.values = true := by
  decide +kernel
noncomputable def c413 : VerifiedNonhalting4 := ⟨c413M,
  GhostNGram.check_neverHalts c413M c413S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c413t_closed)⟩
noncomputable def c414M : Machine 4 := unpackMachine4 24478664817
noncomputable def c414t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff0f0fc0e030c03f30c80fd33f40c100c3c3000f4c0e
noncomputable def c414S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c414t⟩
theorem c414t_closed : every (GhostNGram.checkLocal c414M c414S 1) c414t.values = true := by
  decide +kernel
noncomputable def c414 : VerifiedNonhalting4 := ⟨c414M,
  GhostNGram.check_neverHalts c414M c414S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c414t_closed)⟩
noncomputable def c415M : Machine 4 := unpackMachine4 24798664817
noncomputable def c415tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f403c1000f40f01000c0f03000c0400c1
noncomputable def c415tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc003f0c0fc00c30c0c8300e3c03803c3
noncomputable def c415t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c415tl c415tr
noncomputable def c415S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c415t⟩
theorem c415tl_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tl.values = true := by
  decide +kernel
theorem c415tr_closed : every (GhostNGram.checkLocal c415M c415S 2) c415tr.values = true := by
  decide +kernel
theorem c415t_closed : every (GhostNGram.checkLocal c415M c415S 2) c415t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c415tl c415tr (by decide +kernel) c415tl_closed c415tr_closed
noncomputable def c415 : VerifiedNonhalting4 := ⟨c415M,
  GhostNGram.check_neverHalts c415M c415S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c415t_closed)⟩
noncomputable def c416M : Machine 4 := unpackMachine4 25118664817
noncomputable def c416t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0e0fccc3f00f4cfd00c3c300304c32
noncomputable def c416S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c416t⟩
theorem c416t_closed : every (GhostNGram.checkLocal c416M c416S 1) c416t.values = true := by
  decide +kernel
noncomputable def c416 : VerifiedNonhalting4 := ⟨c416M,
  GhostNGram.check_neverHalts c416M c416S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c416t_closed)⟩
noncomputable def c417M : Machine 4 := unpackMachine4 25374664817
noncomputable def c417tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffd0c0c8003d0c3f403fd03fc000c1000c0f03000fc00fc1
noncomputable def c417tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc303f00cfc0f3f0ff380cf30c3383cce0cf3803f3
noncomputable def c417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c417tl c417tr
noncomputable def c417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c417t⟩
theorem c417tl_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tl.values = true := by
  decide +kernel
theorem c417tr_closed : every (GhostNGram.checkLocal c417M c417S 2) c417tr.values = true := by
  decide +kernel
theorem c417t_closed : every (GhostNGram.checkLocal c417M c417S 2) c417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c417tl c417tr (by decide +kernel) c417tl_closed c417tr_closed
noncomputable def c417 : VerifiedNonhalting4 := ⟨c417M,
  GhostNGram.check_neverHalts c417M c417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c417t_closed)⟩
noncomputable def c418M : Machine 4 := unpackMachine4 25438664817
noncomputable def c418tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf400c100f040fc13ccc0f0f0000c0f0303f0c0fcf0
noncomputable def c418tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33320cff430320f0c83cfd003f430fd033f403fd
noncomputable def c418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c418tll c418tlr
noncomputable def c418trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccf0ce0f338fcce0cc38f30e3c0383c0e3f03830ce
noncomputable def c418trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff00cfc333f003fc0c3f00fcc003f0c0fc3c3f
noncomputable def c418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3315) c418trl c418trr
noncomputable def c418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c418tl c418tr
noncomputable def c418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c418t⟩
theorem c418tll_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tll.values = true := by
  decide +kernel
theorem c418tlr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tlr.values = true := by
  decide +kernel
theorem c418tl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c418tll c418tlr (by decide +kernel) c418tll_closed c418tlr_closed
theorem c418trl_closed : every (GhostNGram.checkLocal c418M c418S 2) c418trl.values = true := by
  decide +kernel
theorem c418trr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418trr.values = true := by
  decide +kernel
theorem c418tr_closed : every (GhostNGram.checkLocal c418M c418S 2) c418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3315) c418trl c418trr (by decide +kernel) c418trl_closed c418trr_closed
theorem c418t_closed : every (GhostNGram.checkLocal c418M c418S 2) c418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c418tl c418tr (by decide +kernel) c418tl_closed c418tr_closed
noncomputable def c418 : VerifiedNonhalting4 := ⟨c418M,
  GhostNGram.check_neverHalts c418M c418S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c418t_closed)⟩
noncomputable def c419M : Machine 4 := unpackMachine4 23662664817
noncomputable def c419t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3f80fe33fbc0330c8cfdf3f40c100c3c3000f7c3e
noncomputable def c419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c419t⟩
theorem c419t_closed : every (GhostNGram.checkLocal c419M c419S 1) c419t.values = true := by
  decide +kernel
noncomputable def c419 : VerifiedNonhalting4 := ⟨c419M,
  GhostNGram.check_neverHalts c419M c419S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c419t_closed)⟩
noncomputable def c420M : Machine 4 := unpackMachine4 1070664937
noncomputable def c420tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x22f299cf4d08bc8009d3422f204cf4d00022756b2c000000006008b380001800001ab5aa400024f56b2c
noncomputable def c420tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x16b54804045ce7ab640000000c804045813ab6422e204e9f608b8a67a7d822e339e9f60045a67ab64
noncomputable def c420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600438160692) c420tll c420tlr
noncomputable def c420tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5e5b39ce7ad79681339eb5e5a99ce7ad796800048301169d5a368045cf568da5e5a00267ac8bca67a6be22f20001a388bc813a6be0009ab597540458003c9d01169d3f314045cf4fcc501160000e088bcce7a6be
noncomputable def c420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872333) c420tl c420tr
noncomputable def c420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x139e933d013a9eac9d5b56b4e734ce604cc0048000), (unpackWindows 4 3 5 0x22f2022c0020000), c420t⟩
theorem c420tll_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tll.values = true := by
  decide +kernel
theorem c420tlr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tlr.values = true := by
  decide +kernel
theorem c420tl_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600438160692) c420tll c420tlr (by decide +kernel) c420tll_closed c420tlr_closed
theorem c420tr_closed : every (GhostNGram.checkLocal c420M c420S 2) c420tr.values = true := by
  decide +kernel
theorem c420t_closed : every (GhostNGram.checkLocal c420M c420S 2) c420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872333) c420tl c420tr (by decide +kernel) c420tl_closed c420tr_closed
noncomputable def c420 : VerifiedNonhalting4 := ⟨c420M,
  GhostNGram.check_neverHalts c420M c420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c420t_closed)⟩
noncomputable def c421M : Machine 4 := unpackMachine4 1070664957
noncomputable def c421tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf403d30f7c3d3333ccc00c3c30f0300c1
noncomputable def c421tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333cbcf2f0f8c32fcf4cfdf3f7c32
noncomputable def c421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c421tl c421tr
noncomputable def c421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c421t⟩
theorem c421tl_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tl.values = true := by
  decide +kernel
theorem c421tr_closed : every (GhostNGram.checkLocal c421M c421S 1) c421tr.values = true := by
  decide +kernel
theorem c421t_closed : every (GhostNGram.checkLocal c421M c421S 1) c421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c421tl c421tr (by decide +kernel) c421tl_closed c421tr_closed
noncomputable def c421 : VerifiedNonhalting4 := ⟨c421M,
  GhostNGram.check_neverHalts c421M c421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c421t_closed)⟩
noncomputable def c422M : Machine 4 := unpackMachine4 23022664817
noncomputable def c422tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff403d00c3c300304cfd
noncomputable def c422tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfe30cbc3e33fbc33
noncomputable def c422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c422tl c422tr
noncomputable def c422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c422t⟩
theorem c422tl_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tl.values = true := by
  decide +kernel
theorem c422tr_closed : every (GhostNGram.checkLocal c422M c422S 1) c422tr.values = true := by
  decide +kernel
theorem c422t_closed : every (GhostNGram.checkLocal c422M c422S 1) c422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c422tl c422tr (by decide +kernel) c422tl_closed c422tr_closed
noncomputable def c422 : VerifiedNonhalting4 := ⟨c422M,
  GhostNGram.check_neverHalts c422M c422S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c422t_closed)⟩
noncomputable def c423M : Machine 4 := unpackMachine4 24302664817
noncomputable def c423t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc3330c8cfdf3f40c100c3c3000f7c3e
noncomputable def c423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c423t⟩
theorem c423t_closed : every (GhostNGram.checkLocal c423M c423S 1) c423t.values = true := by
  decide +kernel
noncomputable def c423 : VerifiedNonhalting4 := ⟨c423M,
  GhostNGram.check_neverHalts c423M c423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c423t_closed)⟩
noncomputable def c424M : Machine 4 := unpackMachine4 20533064897
noncomputable def c424tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c100f4ccc0f300c133c03f000c3c3003c00cc
noncomputable def c424tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcffe00ff03f30fbc3e33f43fd30c8cfe
noncomputable def c424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c424tl c424tr
noncomputable def c424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c424t⟩
theorem c424tl_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tl.values = true := by
  decide +kernel
theorem c424tr_closed : every (GhostNGram.checkLocal c424M c424S 1) c424tr.values = true := by
  decide +kernel
theorem c424t_closed : every (GhostNGram.checkLocal c424M c424S 1) c424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c424tl c424tr (by decide +kernel) c424tl_closed c424tr_closed
noncomputable def c424 : VerifiedNonhalting4 := ⟨c424M,
  GhostNGram.check_neverHalts c424M c424S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c424t_closed)⟩
noncomputable def c425M : Machine 4 := unpackMachine4 2613064997
noncomputable def c425t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f33f4c32f0f80c100c3c30333003d
noncomputable def c425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c425t⟩
theorem c425t_closed : every (GhostNGram.checkLocal c425M c425S 1) c425t.values = true := by
  decide +kernel
noncomputable def c425 : VerifiedNonhalting4 := ⟨c425M,
  GhostNGram.check_neverHalts c425M c425S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c425t_closed)⟩
noncomputable def c426M : Machine 4 := unpackMachine4 7733064997
noncomputable def c426tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c0ff303c3c0fc30000c0f030030c0f330
noncomputable def c426tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f400c1000f433cc3ffc030cc0f3303fcc
noncomputable def c426tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c426tll c426tlr
noncomputable def c426trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0f833320fcc830320f3f433fd0fff43c32
noncomputable def c426trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3cfffe00c3cfcfe3ccf8ff3e3c3f8f3fe
noncomputable def c426tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64574) c426trl c426trr
noncomputable def c426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c426tl c426tr
noncomputable def c426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c426t⟩
theorem c426tll_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tll.values = true := by
  decide +kernel
theorem c426tlr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tlr.values = true := by
  decide +kernel
theorem c426tl_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c426tll c426tlr (by decide +kernel) c426tll_closed c426tlr_closed
theorem c426trl_closed : every (GhostNGram.checkLocal c426M c426S 2) c426trl.values = true := by
  decide +kernel
theorem c426trr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426trr.values = true := by
  decide +kernel
theorem c426tr_closed : every (GhostNGram.checkLocal c426M c426S 2) c426tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64574) c426trl c426trr (by decide +kernel) c426trl_closed c426trr_closed
theorem c426t_closed : every (GhostNGram.checkLocal c426M c426S 2) c426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c426tl c426tr (by decide +kernel) c426tl_closed c426tr_closed
noncomputable def c426 : VerifiedNonhalting4 := ⟨c426M,
  GhostNGram.check_neverHalts c426M c426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c426t_closed)⟩
noncomputable def c427M : Machine 4 := unpackMachine4 9013064997
noncomputable def c427t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03e00c3c003d0c3f43032030040301000c0f0300c33000c1
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c427t⟩
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  decide +kernel
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 15413064997
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfcc32c0f4cfdf0fb0c13304ccc00c3c30030403d
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 16693064997
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd030403d33f4ccc00c3c30f033ccc
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff0fc33f3cffc3ef0c8cf2f3c8c3f
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 23093064997
noncomputable def c430tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc030fcf03cfc0fff03ccc0ff30000c0f0303f0c0f0f0
noncomputable def c430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3f400c1000f40c3d0f33033cc0cc303f0c0c3303fcc
noncomputable def c430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15372) c430tll c430tlr
noncomputable def c430trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0f800f2033c8f03e0f0c833320cff43ffd0c0c83f32
noncomputable def c430trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f000fc0c3f00cfcf3fe3fcf8f0fe3f3f8fffe
noncomputable def c430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62270) c430trl c430trr
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15613) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c430t⟩
theorem c430tll_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tll.values = true := by
  decide +kernel
theorem c430tlr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tlr.values = true := by
  decide +kernel
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15372) c430tll c430tlr (by decide +kernel) c430tll_closed c430tlr_closed
theorem c430trl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trl.values = true := by
  decide +kernel
theorem c430trr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trr.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62270) c430trl c430trr (by decide +kernel) c430trl_closed c430trr_closed
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15613) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 10293065097
noncomputable def c431t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03fc3e303c03e33f4c3230f803d03043c103f0030f0c00f033f00fd
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c431t⟩
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 1) c431t.values = true := by
  decide +kernel
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 23093065097
noncomputable def c432tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f40c10f0403d03f0cfc00c3c300fc03fc
noncomputable def c432tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcff3ffcffe30ffc3f03f8cfe30c8c3ef0f83fe
noncomputable def c432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c432tl c432tr
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c432t⟩
theorem c432tl_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tl.values = true := by
  decide +kernel
theorem c432tr_closed : every (GhostNGram.checkLocal c432M c432S 1) c432tr.values = true := by
  decide +kernel
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 1) c432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c432tl c432tr (by decide +kernel) c432tl_closed c432tr_closed
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 14133065197
noncomputable def c433t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f4c32f0f80c100c3c3033f003d
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c433t⟩
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  decide +kernel
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 15413065197
noncomputable def c434t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f4c32f0f80c100c3c3033f003d
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c434t⟩
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 1) c434t.values = true := by
  decide +kernel
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 23093065197
noncomputable def c435t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e0ffccfd30c83f23ff00c100c3c3033f003d
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c435t⟩
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 1) c435t.values = true := by
  decide +kernel
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 2619464897
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc83fd30c8cfd00f40fdf3f40c1ff30001f330030f0c0ccc3f330c1
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cfc03f0cf3ff83fecffbffe33f80fec3f8c3e3fcbff2f0fbcfe
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 1) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 1) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 7739464897
noncomputable def c437tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccc3ffc030cc3f3c0ff303c3c0f3f03ccc0fc300ccc0f030000c030300f0c03f30
noncomputable def c437tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc83f320c0c833fd0fff43c32033f400fd0c3f4003d0ff3000c1030f43cfd
noncomputable def c437tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c437tll c437tlr
noncomputable def c437trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33f83cfe0c3f8ff3e003f8f0fe3ccf8fc3e0ccf8f03e03fc8303e0f0f83f3e
noncomputable def c437trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3ccfcf3033cc30f33c3ccccf3003c3ffe3fff8f3fe00ff833fe03ff8cc0f
noncomputable def c437tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64766) c437trl c437trr
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c437t⟩
theorem c437tll_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tll.values = true := by
  decide +kernel
theorem c437tlr_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tlr.values = true := by
  decide +kernel
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c437tll c437tlr (by decide +kernel) c437tll_closed c437tlr_closed
theorem c437trl_closed : every (GhostNGram.checkLocal c437M c437S 2) c437trl.values = true := by
  decide +kernel
theorem c437trr_closed : every (GhostNGram.checkLocal c437M c437S 2) c437trr.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64766) c437trl c437trr (by decide +kernel) c437trl_closed c437trr_closed
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 2) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 9019464897
noncomputable def c438tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc01ff30001c007ccc00c3c303330fcc
noncomputable def c438tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd00f40fd33f70c13c07f0103073c1
noncomputable def c438tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c438tll c438tlr
noncomputable def c438trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fe30fbc3e03f8ff230c83f2cfcbff2
noncomputable def c438trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f00fc33cffef3f83fecffbffe
noncomputable def c438tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c438trl c438trr
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c438t⟩
theorem c438tll_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tll.values = true := by
  decide +kernel
theorem c438tlr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tlr.values = true := by
  decide +kernel
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c438tll c438tlr (by decide +kernel) c438tll_closed c438tlr_closed
theorem c438trl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438trl.values = true := by
  decide +kernel
theorem c438trr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438trr.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c438trl c438trr (by decide +kernel) c438trl_closed c438trr_closed
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 10299464897
noncomputable def c439tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffd30c80c100f4cfdffc0ccc00c3c30f3c0fcc
noncomputable def c439tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3fffec03f0cff3f83fe0fcbc3e33f8ffe
noncomputable def c439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c439tl c439tr
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c439t⟩
theorem c439tl_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tl.values = true := by
  decide +kernel
theorem c439tr_closed : every (GhostNGram.checkLocal c439M c439S 1) c439tr.values = true := by
  decide +kernel
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 1) c439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c439tl c439tr (by decide +kernel) c439tl_closed c439tr_closed
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 15419464897
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ff4cfdf3f403d03070c130f7001ff30001f330030f0c0ccc3f30c01
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33ffc0ff0ff3ff83fecffbffe33fbff2f0fb3f2f0c83f23fcbcfe
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 1) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 1) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 16699464897
noncomputable def c441tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f2f3f403d33f4c320304fccff30ccc00c3c30f3330c1
noncomputable def c441tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3fffffb3fe3ffb03ff3fb0fe33fbc3effc8c3e03f83fe
noncomputable def c441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c441tl c441tr
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c441t⟩
theorem c441tl_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tl.values = true := by
  decide +kernel
theorem c441tr_closed : every (GhostNGram.checkLocal c441M c441S 1) c441tr.values = true := by
  decide +kernel
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 1) c441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c441tl c441tr (by decide +kernel) c441tl_closed c441tr_closed
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 20539464897
noncomputable def c442tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3f300c100f4ff000c3c3033c0ccc
noncomputable def c442tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff3ffb03fc3fccfe30c83f2f0f83fe
noncomputable def c442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c442tl c442tr
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c442t⟩
theorem c442tl_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tl.values = true := by
  decide +kernel
theorem c442tr_closed : every (GhostNGram.checkLocal c442M c442S 1) c442tr.values = true := by
  decide +kernel
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c442tl c442tr (by decide +kernel) c442tl_closed c442tr_closed
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 21819464897
noncomputable def c443tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc1ff300c1c307ccc00c3c303330fcc
noncomputable def c443tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff4cfdf3f703d3f07fc100f70fd
noncomputable def c443tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15553) c443tll c443tlr
noncomputable def c443trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fbc3e03fbff20fcb3f23fc8c3e
noncomputable def c443trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcffef3f83fecffbffe
noncomputable def c443tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c443trl c443trr
noncomputable def c443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c443tl c443tr
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c443t⟩
theorem c443tll_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tll.values = true := by
  decide +kernel
theorem c443tlr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tlr.values = true := by
  decide +kernel
theorem c443tl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15553) c443tll c443tlr (by decide +kernel) c443tll_closed c443tlr_closed
theorem c443trl_closed : every (GhostNGram.checkLocal c443M c443S 1) c443trl.values = true := by
  decide +kernel
theorem c443trr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443trr.values = true := by
  decide +kernel
theorem c443tr_closed : every (GhostNGram.checkLocal c443M c443S 1) c443tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c443trl c443trr (by decide +kernel) c443trl_closed c443trr_closed
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 1) c443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c443tl c443tr (by decide +kernel) c443tl_closed c443tr_closed
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 7739464997
noncomputable def c444tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffd0c3f43cfd000f43fcc003040c3d3ffc0ff303cfc00c30000c0f0303f0c033cc
noncomputable def c444tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fff80f0f03ff803fe3cff83ffe0c3f8fc3e3fcf80ff20f0c83f323c0f83cfe
noncomputable def c444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c444tl c444tr
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c444t⟩
theorem c444tl_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tl.values = true := by
  decide +kernel
theorem c444tr_closed : every (GhostNGram.checkLocal c444M c444S 2) c444tr.values = true := by
  decide +kernel
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 2) c444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c444tl c444tr (by decide +kernel) c444tl_closed c444tr_closed
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 20539464997
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f40cfd00f04003d003f43ccc0cf300cf0000c0f0300c33000c1
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc0f3f0c3f80cfe00ff8333e0fcf8303e00fc80ff23c0f800fe
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 2 3 2 0xc0), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 2619465097
noncomputable def c446tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc007ffc0007cfc00c3c3033f0ffc
noncomputable def c446tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbcfdcff70fdc30403dc0f4cfd
noncomputable def c446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c446tll c446tlr
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33cffe0ffb3fefff8cfe03fb0fe30fb3f23fcbff2f0fbcfe
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c446t⟩
theorem c446tll_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tll.values = true := by
  decide +kernel
theorem c446tlr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tlr.values = true := by
  decide +kernel
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c446tll c446tlr (by decide +kernel) c446tll_closed c446tlr_closed
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 10299465097
noncomputable def c447tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fc0fff030fc3cfc0fff00f3f0ff303c3c0fc30000c0f0303ccc0fcf0
noncomputable def c447tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff20c0f83f320f0c8333200fc833fd0fff430fd000f40c3d0f3f43032
noncomputable def c447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c447tll c447tlr
noncomputable def c447trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcfe00ff80cfe0c3f8f0fe0f3f83f3e3fcf8333e0f0f8fc3e3ccf800fe
noncomputable def c447trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf3fc3cf0cf3f33cf00f3f03c3ffe3cff80ffe3fff8f30f
noncomputable def c447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c447trl c447trr
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c447t⟩
theorem c447tll_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tll.values = true := by
  decide +kernel
theorem c447tlr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tlr.values = true := by
  decide +kernel
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c447tll c447tlr (by decide +kernel) c447tll_closed c447tlr_closed
theorem c447trl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trl.values = true := by
  decide +kernel
theorem c447trr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trr.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c447trl c447trr (by decide +kernel) c447trl_closed c447trr_closed
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 15419465097
noncomputable def c448tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff4cfdf3f403d03070c1f0f7001fff0001f3f0030f0c0cfc3ff3c01
noncomputable def c448tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff3ff83fecffbffe33fbff2f0fb3f2f0c83f23fcbcfe
noncomputable def c448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c448tl c448tr
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c448t⟩
theorem c448tl_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tl.values = true := by
  decide +kernel
theorem c448tr_closed : every (GhostNGram.checkLocal c448M c448S 1) c448tr.values = true := by
  decide +kernel
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c448tl c448tr (by decide +kernel) c448tl_closed c448tr_closed
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 16699465097
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8cfdf3f4c323ff00c100c3c3033f003d
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffffbc3ff3fc3fef0f8cfef3f8ffe
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 20539465097
noncomputable def c450t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff0ffcff33f83f2f0f83fe33f40c100f4cfc00c3c303ff0c32
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c450t⟩
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 1) c450t.values = true := by
  decide +kernel
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 21819465097
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3200f4cfd3ff4ffc00c3c3033f00c1
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffffbc3ff3fc3fef0f8cfef3f8ffe
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 1) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 1) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 23099465097
noncomputable def c452t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffc3ff3fc3fef0f8cfe3ff8c3200f4cfd3ff0030f0c0cfc03043f2
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c452t⟩
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 1) c452t.values = true := by
  decide +kernel
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 20539465197
noncomputable def c453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f43c100f40fd33f0ffc00c3c300fc00c1
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff33f83fe3ffbc3e30c83f230f80fe
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c453t⟩
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tl.values = true := by
  decide +kernel
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 1) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 1) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 4990664817
noncomputable def c454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ec0f8cfd0ff4c320f0403d00c3c3003040fd
noncomputable def c454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf0f3ccf30fcc0cf0ff8ffef0f80fe33f80f3
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c454t⟩
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tl.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 1) c454tr.values = true := by
  decide +kernel
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 1) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 6206664817
noncomputable def c455tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d03f43c1cf04fc1c3c00c100c3c3003c30c1
noncomputable def c455tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333f00f033f0cff0f803333f4c3230f800f
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c455t⟩
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tl.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 1) c455tr.values = true := by
  decide +kernel
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 1) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 7742664877
noncomputable def c456tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3333030cc3c3300ccc00330000c330303c0c30330
noncomputable def c456tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30c30cf0c30030c0c033300c3c033030c
noncomputable def c456tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62256) c456tlll c456tllr
noncomputable def c456tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cc133307ccc10f3040cc13cc3000c1c03070cc1
noncomputable def c456tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f4c0fdf03f4c33d000f4033dc0cf7c33d
noncomputable def c456tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c456tlrl c456tlrr
noncomputable def c456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209676) c456tll c456tlr
noncomputable def c456trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3032cf3f4c032f00cbccfd033f70cfd333f43cfd
noncomputable def c456trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333c80cf2c33c830f2c03c8c0f2f03cb30f2
noncomputable def c456trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c456trll c456trlr
noncomputable def c456trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033f333e3ccf8f03e0f3cb3cf2cc0f8333e
noncomputable def c456trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf33fcccf0f33f0ccf0c33f30cf0333ccccf
noncomputable def c456trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245967) c456trrl c456trrr
noncomputable def c456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249074) c456trl c456trr
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0xfcc3f0cc00), c456t⟩
theorem c456tlll_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tlll.values = true := by
  decide +kernel
theorem c456tllr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tllr.values = true := by
  decide +kernel
theorem c456tll_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62256) c456tlll c456tllr (by decide +kernel) c456tlll_closed c456tllr_closed
theorem c456tlrl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tlrl.values = true := by
  decide +kernel
theorem c456tlrr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tlrr.values = true := by
  decide +kernel
theorem c456tlr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c456tlrl c456tlrr (by decide +kernel) c456tlrl_closed c456tlrr_closed
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209676) c456tll c456tlr (by decide +kernel) c456tll_closed c456tlr_closed
theorem c456trll_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trll.values = true := by
  decide +kernel
theorem c456trlr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trlr.values = true := by
  decide +kernel
theorem c456trl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c456trll c456trlr (by decide +kernel) c456trll_closed c456trlr_closed
theorem c456trrl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trrl.values = true := by
  decide +kernel
theorem c456trrr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trrr.values = true := by
  decide +kernel
theorem c456trr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245967) c456trrl c456trrr (by decide +kernel) c456trrl_closed c456trrr_closed
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249074) c456trl c456trr (by decide +kernel) c456trl_closed c456trr_closed
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 7742664977
noncomputable def c457tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf40c100f7ccc0c33f0cff33ff0fcc3cf00cc003030c3c303cc3c0c
noncomputable def c457tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3c0cf333fcfe3cfbf3efff8c3e33c8ff230c8cfd3ff40323ccbc3e
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c457t⟩
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tl.values = true := by
  decide +kernel
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 1) c457tr.values = true := by
  decide +kernel
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 1) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 9022664877
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xccf4f3d00f40c1c30433d3c04301cc07c3000c0c30f033f01
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033cc3ef0fb0cf33cb03230c8cfd03f70fdf3f7cf2
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 1) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 1) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 9022664977
noncomputable def c459t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cccf30f8c3233cbc3e0cf40c100f7c0c00c3c300c04cfd
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c459t⟩
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 1) c459t.values = true := by
  decide +kernel
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 9022665177
noncomputable def c460tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33d03f40c10f0403df3f3ffc00c3c30f0f0301
noncomputable def c460tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf0f3ccfe3ff80cf3fc8c3e0ff4c3233cbc3e
noncomputable def c460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c460tl c460tr
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c460t⟩
theorem c460tl_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tl.values = true := by
  decide +kernel
theorem c460tr_closed : every (GhostNGram.checkLocal c460M c460S 1) c460tr.values = true := by
  decide +kernel
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 1) c460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c460tl c460tr (by decide +kernel) c460tl_closed c460tr_closed
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 11326664817
noncomputable def c461tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd03ff40fc1000f430fd0cfc03ff0000c0f03000fc000c1
noncomputable def c461tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf03f3c3ffe033cc30cf0c3f83cfe03cc8f03e00cf833fe
noncomputable def c461t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c461tl c461tr
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 2 3 2 0xc0), c461t⟩
theorem c461tl_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tl.values = true := by
  decide +kernel
theorem c461tr_closed : every (GhostNGram.checkLocal c461M c461S 2) c461tr.values = true := by
  decide +kernel
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c461tl c461tr (by decide +kernel) c461tl_closed c461tr_closed
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part105
