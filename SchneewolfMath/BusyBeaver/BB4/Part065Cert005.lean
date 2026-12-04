import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part065
noncomputable def c477M : Machine 4 := unpackMachine4 14787109287
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c800dc034032f0300310000c003033031
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc0ffc3fccffc3cccf3f0cb03303cfcf3
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 1) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 1) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 14787189287
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233c8c3200f703d03cbccc00c4c0c0000c003333031
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffffc3fc3ffcfffff3c0ff3f3c0cc3f33fcc0ff
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 1) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 1) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 15107109287
noncomputable def c479tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300c0ff033fc00cf033cc000f0333c0cc3033f000c3033c00000033000ccc003cc0
noncomputable def c479tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30034cc0d000c43fcccff300f310cf3330cccf333330c0f0333c0ccfc3333cc
noncomputable def c479tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c479tll c479tlr
noncomputable def c479trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ccccf33300cc33f20ffc8cc330f0cb3032030c8cf0d30c340f0d0c0cb3c32
noncomputable def c479trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff333fc00ff303fcc3ff30cfcc03f330fcc3f3303ccccf333fcccf3f
noncomputable def c479tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 243) c479trl c479trr
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 781) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c479t⟩
theorem c479tll_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tll.values = true := by
  decide +kernel
theorem c479tlr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tlr.values = true := by
  decide +kernel
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c479tll c479tlr (by decide +kernel) c479tll_closed c479tlr_closed
theorem c479trl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trl.values = true := by
  decide +kernel
theorem c479trr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479trr.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 243) c479trl c479trr (by decide +kernel) c479trl_closed c479trr_closed
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 2) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 781) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 15107189287
noncomputable def c480tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3300cccc333fc003f003fc00c0333cc00cf0030c0000033000cc30333c0
noncomputable def c480tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300f4033dcff30003103cc433ccccf303ccc0c33330cccf3303fcc
noncomputable def c480tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c480tll c480tlr
noncomputable def c480trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f3333cc3ff2cf3c833f2300cf30f2033c8303203cf4cf3d0c3c83cf2
noncomputable def c480trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff333fc03ff30ffccf3f003fcc03f30fcccff330cfcc0ff
noncomputable def c480tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c480trl c480trr
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c480t⟩
theorem c480tll_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tll.values = true := by
  decide +kernel
theorem c480tlr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tlr.values = true := by
  decide +kernel
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c480tll c480tlr (by decide +kernel) c480tll_closed c480tlr_closed
theorem c480trl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trl.values = true := by
  decide +kernel
theorem c480trr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480trr.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c480trl c480trr (by decide +kernel) c480trl_closed c480trr_closed
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 15196645287
noncomputable def c481tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf320038ff100c8c3200c4cf10000c0c3c303f1
noncomputable def c481tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f303ff033cccc0f3fc38ccef03830e3c3bcce
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tl.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 1) c481tr.values = true := by
  decide +kernel
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 15228645287
noncomputable def c482t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc0ff3ff8cfe0ffb0330fc83f130c80310000c0c33c7c3e
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c482t⟩
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  decide +kernel
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 15235053287
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f33cb03303ff00dc0c400d33300003000c0c00c4c32
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 15235061287
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f33cb03303ff00dc0c400d33300003000c0c00c4c32
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 15235069287
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c83032ccf3000313003430cccc330300c000033000cc03033cc
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff303fc03ff30ffcc0f3300ff33f2cc3c833f2300cc00ff
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 15235093287
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fc03ff300cc30320c3c8c03f0003430cc000c730000000030000c030c00d
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 15235101287
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x300d30cbc31c0c4c310034cccf330c0c0000c00f030031
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3ff03333cbcf2c0fccff
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 1) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 15235109287
noncomputable def c488t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc03ff0c3c8c033300fc003130034300c0000330000c3303032
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c488t⟩
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  decide +kernel
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 15235133287
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f33cb03303ff03dc0c403d33300003000c0c00c4c32
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 15235141287
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c32c0c4c3100f4cccf330c0c0000c00f030031
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3ff03333cbcf2c0fccff
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 15235149287
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03f33cb03303ff03dc0c403d33300003000c0c00c4c32
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 15235173287
noncomputable def c492tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330cc3f00c0c3c330c03300f000000c000303cc0
noncomputable def c492tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3dc0f73313cc7f3100c7031f330fccff30331
noncomputable def c492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3276) c492tll c492tlr
noncomputable def c492trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033cccfcf23fcbff230c8f32ccf4f3dfcf4cf2
noncomputable def c492trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffff0ff0fff3ff0cff33fcfcc03fc0fc0ff
noncomputable def c492tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12531) c492trl c492trr
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c492t⟩
theorem c492tll_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tll.values = true := by
  decide +kernel
theorem c492tlr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tlr.values = true := by
  decide +kernel
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3276) c492tll c492tlr (by decide +kernel) c492tll_closed c492tlr_closed
theorem c492trl_closed : every (GhostNGram.checkLocal c492M c492S 1) c492trl.values = true := by
  decide +kernel
theorem c492trr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492trr.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 1) c492tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12531) c492trl c492trr (by decide +kernel) c492trl_closed c492trr_closed
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 1) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 15235189287
noncomputable def c493t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc03ff0c3c8c033300fc0031300f4300c0000330000c3303032
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c493t⟩
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 2) c493t.values = true := by
  decide +kernel
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 15299061287
noncomputable def c494t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0fff03fc0cccf303ff00dc0c400d33300003000c0c00c4c32
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c494t⟩
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  decide +kernel
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 15299109287
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c32003700d00c8fcc00c4c0c0000c003333031
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff0fcf3f303cf0f333ccff3
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 15299141287
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4c32c0c4c3100f4cccf330c0c0000c00f030031
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3ffcf3c0cccf3c0fccff
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 15299189287
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3203cb03100f703d3330fcc0000c003030031
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff03f03ff0ff0fcf3f333cb03333ccff3
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 15180645367
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32cfc4ff1ffc70310000c0c00c43f1
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ff0f303ffcce003b00e33380f3
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 14396645367
noncomputable def c499t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03e0f0cc320000c0c00c40f2
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c499t⟩
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  decide +kernel
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 15036645367
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccbfcc00c4c323c33f0c0000c0cf033ccc
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff0fcc0ff33fcf3e0fc803e30f80fe
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 14595077427
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc32c00c0310003c0030f0c0d
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 15235077427
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3037cfc00c7c3c0003c0030f0cfc
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fff03330c8cf2f3c80ff
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 14086309427
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3200380310003c0030f0c0d
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 14089509427
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3200380310003c0030f0c0d
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 14102309427
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3200380310003c0030f0c0d
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 14105509427
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3200380310003c0030f0c0d
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 14121509427
noncomputable def c507tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3034c31f0c7c3c0003c0030f0031
noncomputable def c507tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3e30cbc3200fbc3e
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c507t⟩
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tl.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 1) c507tr.values = true := by
  decide +kernel
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 14124709427
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3200f80310003c0030f0c0d
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 14134309427
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3103f0cfcf3f0c3c0003c000303c3c
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff30fbc3e03fccf23037c0d30c803e
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 14595117427
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34c3c3cf00313c03f000000c00f003cc0
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff000c0c300fc3323c3403230c8f32
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 15235117427
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc0ff00cc0f20fc83f330340310037c000000c0030f0c32
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 14127981427
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40310fc4c3df0f3cfc0003c0030f3ffc
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffef0fc0fffff4c32f3f43fd3ff4cfe
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 14102389427
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3380ff30c8c3d3cf4f323cf3cc030f03000003c00fc00031
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 14118389427
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3203f80310003c0030f0c3d
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 14121589427
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3203f80310003c0030f0c3d
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 14124789427
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c3df0f7c3c0003c0030f0031
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fccfe30fbc3e03fbcfe
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 14127989427
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80fe30fc0310003c0030f0c3d
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 14134389427
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffc30f3c3c0003c000f00cfc
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffccfef3f80ff33c8ff230f7c3d30c80fe
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 14083197427
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30f4c3230f0000f000031
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 14604645487
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c83f2ccc8f3203cb03230c8f3c0000c3c00c4332
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0c0fff30c3c33f0ff03030cf0e303830ef00ccc3
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 14607845487
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff003f00cc320000c3c00c4c0e
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 14614245487
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0e300fc0300c4c32000003c30f000e
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 14620645487
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc0c3f30fc033038f0efc0cf3230c833200c400030f0f3c00c800e
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 14652645487
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e0cc8f320fc80310000c3c3cf0c32
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c3ff0c0c303fbc03fc0fcc3
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 14655845487
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30fbc0300c400030f0c32
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 15171197487
noncomputable def c526tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f403130f7c3df0f0cfc0003c0030f3cfc
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff30cbc33f0fccff
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c526t⟩
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tl.values = true := by
  decide +kernel
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 1) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 15244645487
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3003bc00e3cfc830320cfcbf3f2000c4f3fcfcff3f03c00000303c0cff30032
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc0fff3c3fff0ff0fffcc0f3f03ccf0333c33bf0cefc0cc00ff
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 15254245487
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce00c4c323cc833c000030030f0f3c
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcff3ffcccf33f3bc33fccfcf3
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 15260645487
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30e30c8f320fc80310000c3c3cf0032
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3f3ffcc0f33f3bc33fccfcf3
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 15286245487
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cccfef3f80ff00c4ffcfff3c3c0000c3c0ff0c32
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 15292645487
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3fef0cc3f330c83f20000c3c00c4cfe
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 14467157547
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc32f00cc3f00c4c3d0003c0030f00fd
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 15107157547
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f403130f7c3df0f0cfc0003c0030f3cfc
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3f03fccff30cbc330ff4ffdfff4c3f
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 1) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 14127981547
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d03f40310fc4c3df0f3cfc0003c0030f3ffc
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffef0fc0fffff4c32f3f43fd3ff4cfe
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 1) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 14342245567
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c80ce0f0c031000003c30f0c32
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 14982245567
noncomputable def c536tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff0031cff3cfc0ff0ffcc3f3c3c03f303c000003c30f0cfc
noncomputable def c536tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff3f383f333fc0ce33383f203c8cf23fc83ce
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c536t⟩
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tl.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 1) c536tr.values = true := by
  decide +kernel
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 15174245567
noncomputable def c537tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc43f10ff33fc3ff00fcc3f303c000003c30f0cfc
noncomputable def c537tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3ce3f383f33fc80ce03c8cf20fc8cce
noncomputable def c537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c537tl c537tr
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537tl_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tl.values = true := by
  decide +kernel
theorem c537tr_closed : every (GhostNGram.checkLocal c537M c537S 1) c537tr.values = true := by
  decide +kernel
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c537tl c537tr (by decide +kernel) c537tl_closed c537tr_closed
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 15180645567
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30c8ff1ffc4032c0c43f10000c3c00c73f1
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff03cf0f303fcccec0380cec33bcce
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 14127981567
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f7c3d0fc4c3d03f7cfcfff0c3c0003c00f0f0031
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cffffffc3ffff8c3f03fccfef3f8c323ff7ffd03f8ffe
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 14127989567
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80fe30fc0310003c0030f0c3d
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 14127997567
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80fe30fc0310003c0030f0c3d
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 14137477567
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c80fe33f83f10000c3c00c43cd
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 14137557567
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff33fcc3203f8cfe00c43f10000c3cf0f03fd
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 14396645567
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff03f83fe0f0c03130c8cfc0000c3c3ff03f2
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 15036645567
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffc0ff33fcffe33f83fe0fcc3f200c4c32f3f000030f3c3cfff00fe
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 14399845567
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff03f83c300c400030f0c32
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 15039845567
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323ff3ffc00c4cfc0000c3cf0f3cfc
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f333f83fe3ff80ff
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 1) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 15747069267
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33323c3703230c803100003000c30c0d
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c33f0f3f203cb0f20fc8cc3
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 15747069287
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8f0dc0c803100003000c30c0d
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c33f0c0c33ccb0f2cfc8cc3
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 15747069327
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c0ffcfc8f32c3c8cc330c8f0dc0c8031000030c3037332
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 15747069347
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c0ffcfc8f32c3c8cc330c8f0dc0c8031000030c3037332
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 15747069367
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8f0d00c803100003000c30c0d
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccc33f0f3f2ccc8f32c3c80c3
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 15747069387
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff330cfc3cfc8f32c3c800330c8f0dc0c8031000030c3037332
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 15747069427
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c8c0d0c34f0d3f0033c00003003300031
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc30f0cfc3c3c83f2ccc8f3203cb3f2
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 15747069487
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc32330cc0d000033c00c7032
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 15747069567
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8f0dc0c803100003000cf0c0d
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c33f0f3f23cc80f2c3c8cc3
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 1) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 15747069587
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccc33f0f3f23ccb0f2030cc323c3703200c40000c0033c3037332
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 15878269207
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032ccc4c0d333703100000c000c4331
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff30e33cb00e0c38cc3
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 15894269207
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c0ff0c3b0f2cfc8cc3cccb03230c8c0d00000313c34f32
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 15910269207
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc8f0dc0c8c3200c4c0d0000cc03f0030d
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccc30f0cfc3cfc833e03cb0f20fc80c3
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 15926269207
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cc8332cccb0323334fcd30c830d0cc4c0d3f000000300cc000c4f0d
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcfc303fccc3cff80c30f0f33ec0f833ecfcb0f233c83f23fcb0fe
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 15942269207
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cbcf13037c0d30c7c31000300000c4cf1
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fff3f03fccfff30c33ff0cbc0e330cf3f
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 15974269207
noncomputable def c563t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fcf3ffcffcc3f0f8cc30cff0323037c0d33c4000f000031f3c4c32
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c563t⟩
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  decide +kernel
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 16387069227
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff03230c8cf30f30031000000c0330c0d
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 16387069287
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3233ccc0d00003cc00c7032
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 16387069327
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccff3c3cb3323ccb3f2c0c8c0d3c343cc000030000c4c32
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 16387069427
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccf3f3cf0323037c0d30cbffc0ff0ffc33f0000f003c3cf3f0031
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 16387069487
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff3ccc3233cc0fff0340313034ffc00003fcfff3032
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 16470269207
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c83cdc0c8c0d000030000c4f0d
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf33fcc0ce3ccb0f2cfc83ce
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 16534269207
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccff3cfc8f32c3c83ce30c8f0dc0c803100003003037332
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 16566269207
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c320c34ccd3f340310cc43c00000cc03f00c0d
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0fff3fe33cc3f3c0fb0fe33c83f23fc83fe
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 16582269207
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffcffc0ffc038cf3c3fcccdc0cb03100000313034c32
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 15606277207
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cbccd00cbc0dfcc4c0d333733130c433100c400003030c0c0c4f31
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fffcffcffff3ff0ff33fc3ffc0fc0c3c30c03e33cbcf2c00c0ff
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 15875077207
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xc00c0ff303400000c4c32
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 16387077207
noncomputable def c575tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc310cc7fc000c70310f033c00000cc0f300fc0
noncomputable def c575tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf334f0dfc34ccdf03430d3cc7f31303730d
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c575tll c575tlr
noncomputable def c575trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cfff2c0cc0f333cbcf2ff34c32f0c8ff2
noncomputable def c575trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccffcfcf03f03ffcff
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c575t⟩
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tll.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tlr.values = true := by
  decide +kernel
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 1) c575trl.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575trr.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 1) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 16515077207
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3233c8ccdf334c3230c4c0d0000031c0c7c0d
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccffc0cf03f03ffcff
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 16579077207
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c32c0ccccdf334c3230c4c0d0000031c0c7c0d
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccfff3cf03f03ffcff
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 15619093567
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc0f20f0cc0d000003c00c4c32
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 16111909207
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc03e30ccc0d0003c0000c4c32
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 15606357207
noncomputable def c580t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff330fcc3c0fb03230cbc033cf4c3d0cf7cc00000cc000c7f3d
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c580t⟩
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  decide +kernel
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 15747157267
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccc8f323cf703230c8f0c00c4c0c00003000c30c3d
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc303ffcc30f0cfc3f00ff03c3c83f2cfc8cc3
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 15747157527
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d0cc4c3d00c4ffcfff3c31f3f00fc33f0c3c00003c0f0f03fc
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffffff33ffc3f03ffcff3fcbc3233cbffdf3f4ffd30cbc03
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 15747157547
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f40310000c3cf0f3c31
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcc3f30cbc32f00fc3f
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 15747157587
noncomputable def c584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30cbc0300c400030f0c3d
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c584t⟩
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  decide +kernel
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 16387157327
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc0fffcccf32f0cfcf33cf403130f4ccc000030c3f30c32
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 16387157347
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f7f3d33f433d30f7c3d3cf7c31ff300310f300003333ccc3f30331
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff0ffc0ffffcfc3f33ffcf3f0cccf333cbffd30cbc323fc8ff3
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 16387157527
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3d33f433100c7c3130f43fc3ff0cfc00003c0f3f3ffc
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fffffccfff0fc0fff3fccf23fc8c323ff7ffdf0cbc33
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 16387157547
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0cfffd30c80ff0ff4c3df0f7cfc0000cfc00c4ffd
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 16387157587
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f40310000cfcf3f3c31
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0cbc33f0fccff
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 15375973547
noncomputable def c590tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x576395e3000015346578c001614d195e306c985346578c0531b95e4d1240000000000800000095e4c2000000257934452131b95e4d124
noncomputable def c590tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x531b0000050184c6c001d8d500000793763540053257978db00000000763546c985d8e578c1b2580005e33c6c96257978cf0531b00076354
noncomputable def c590tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1518106926640) c590tlll c590tllr
noncomputable def c590tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1500001d2d00001195e4c5400008e57931531b5400007474000001d8c501000000002140400007930850100001e4d1140400004dd8c501
noncomputable def c590tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x584c7934656d31b2405e38584c6c97978e16100531e4d195b4960f8e57974d00015e5e384c4960f4657974d14c6d195e5d34531b8e57974d
noncomputable def c590tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 92709117229) c590tlrl c590tlrr
noncomputable def c590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 583956638467329) c590tll c590tlr
noncomputable def c590trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x54657938584c6d346525e4531b7639497984c6dd8e525e4960f0000177500530076395b4584c01d8e56d26130076395b4531b4d194979
noncomputable def c590trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1b26195e5cc8e0001657933119b2610005cc8e0058657973238000500000b0a00016395e4e14c6c98e57938531b1400001c08000595e4cb0a
noncomputable def c590trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 218567770870661) c590trll c590trlr
noncomputable def c590trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x14c46579b4f00000000b545c00007932d5176c96257933d1c531b0001d51700015e4dd3238c6c97934589631b240763625a131b0001d517
noncomputable def c590trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6c960001d3e3c014c00001b770053257936ddc584c8e579b5f2613000006d7c584c46579b5f26131195e6d7c984c8e579b5f
noncomputable def c590trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1428317248335) c590trrl c590trrr
noncomputable def c590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 21475314830) c590trl c590trr
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 167454218413421) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x76395346501d8e395e46579e4dd0007657970005e5793793440000), (unpackWindows 11 3 6 0x1b26100586131b14c6db25826130584c00530c6c9000140000), c590t⟩
theorem c590tlll_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlll.values = true := by
  decide +kernel
theorem c590tllr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tllr.values = true := by
  decide +kernel
theorem c590tll_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1518106926640) c590tlll c590tllr (by decide +kernel) c590tlll_closed c590tllr_closed
theorem c590tlrl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlrl.values = true := by
  decide +kernel
theorem c590tlrr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlrr.values = true := by
  decide +kernel
theorem c590tlr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 92709117229) c590tlrl c590tlrr (by decide +kernel) c590tlrl_closed c590tlrr_closed
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 583956638467329) c590tll c590tlr (by decide +kernel) c590tll_closed c590tlr_closed
theorem c590trll_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trll.values = true := by
  decide +kernel
theorem c590trlr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trlr.values = true := by
  decide +kernel
theorem c590trl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 218567770870661) c590trll c590trlr (by decide +kernel) c590trll_closed c590trlr_closed
theorem c590trrl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trrl.values = true := by
  decide +kernel
theorem c590trrr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trrr.values = true := by
  decide +kernel
theorem c590trr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1428317248335) c590trrl c590trrr (by decide +kernel) c590trrl_closed c590trrr_closed
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 21475314830) c590trl c590trr (by decide +kernel) c590trl_closed c590trr_closed
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 2) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 167454218413421) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 15407973547
noncomputable def c591tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfd30f7c3d0cc4031f0c43f13ff3cfc0ff00fc00003c033f3ffc
noncomputable def c591tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fc3ff03fcffef0fccff3fcbc3233cbffd0ff4ffd30c8cfe
noncomputable def c591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c591tl c591tr
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c591t⟩
theorem c591tl_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tl.values = true := by
  decide +kernel
theorem c591tr_closed : every (GhostNGram.checkLocal c591M c591S 1) c591tr.values = true := by
  decide +kernel
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c591tl c591tr (by decide +kernel) c591tl_closed c591tr_closed
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 15619173567
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff30c83f20f0cc3d33f43fc00000fc00c4ffd
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 15619173587
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff30c83c300c400003f0c3d
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 16259173587
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd00c4c3df0f43fc00000fc33f0ffc
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc3f33ff7ffd30c80ff
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 15366381367
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03f4c3233383f1000300c00c4c3d
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 15366381567
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd0fc4c3d03f73fc000303cc3f0031
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcfce03fcff23ff4c3233c8cce
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 15375981207
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fd33f7cfd03f4c3df0f70fd3fc43f1cfc7031000003130c7ff1
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ff3ffc3ff03f03fccff3f38ccef338c323ff7ffdf0cbfce
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 15407981207
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0fc4c3d0000031f0c7c3d
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc0ff33ffcff33f8ffefff4c32f0cbc3f
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 15398389427
noncomputable def c599t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3203f80310003c0030f0c3d
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  decide +kernel
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 16780693207
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc323038cc3003700d0000c0000c7032
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 16780773207
noncomputable def c601tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x82e007bed420b8000fb5002e007bed416b801efb505c18003ed400b8000fb50000000004000003ed91000016003ed416b8000fb50
noncomputable def c601tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20b801f69b1000007db2b40b801f69b15ae007da6c570a000079d00016c88a040ba000079d83280001e7570a000f7a5
noncomputable def c601tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c601tlll c601tllr
noncomputable def c601tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1705bdf69c102d6f7da7056b5bdf69c182d6f7da70570581f69c102d607da7056b581f69c182d607da704005bdf69c1
noncomputable def c601tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1705800f82602d6003e0996b5800f82682d6003e098002bed948a5c180000e080b80000382000a00012280058000826
noncomputable def c601tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252173476738) c601tlrl c601tlrr
noncomputable def c601tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1478453697) c601tll c601tlr
noncomputable def c601trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb9800f4da82e000018f96b8000f63e5c18003d369706000063e5ad607be09a0b581ef8260016fb660996b8000063e
noncomputable def c601trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x17060007a3302e007d9998000000959700016ca565d6b981ef4da82e6003d369709800f4da02e607bd36a0b981ef4da
noncomputable def c601trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1561623327962) c601trll c601trlr
noncomputable def c601trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16b581e95cf0016001e90c00581e95cf02d607a573d6b801e9a335ae0001e8ce0b80007a3302e007a68ce0b801e9a33
noncomputable def c601trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1705bde95cf02d6f7a573d6b5bde95cf82d6f7a573e0b801e95cf5c1607a573c0b801e95cf5ae007a573c005bde95cf
noncomputable def c601trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2247746295247) c601trrl c601trrr
noncomputable def c601tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49392155187) c601trl c601trr
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48723064870) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x3ed903ec07bc0078000), (unpackWindows 10 3 5 0x20b82d7002e0b831705c16b5ad605ac0058000), c601t⟩
theorem c601tlll_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlll.values = true := by
  decide +kernel
theorem c601tllr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tllr.values = true := by
  decide +kernel
theorem c601tll_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c601tlll c601tllr (by decide +kernel) c601tlll_closed c601tllr_closed
theorem c601tlrl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlrl.values = true := by
  decide +kernel
theorem c601tlrr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlrr.values = true := by
  decide +kernel
theorem c601tlr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252173476738) c601tlrl c601tlrr (by decide +kernel) c601tlrl_closed c601tlrr_closed
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1478453697) c601tll c601tlr (by decide +kernel) c601tll_closed c601tlr_closed
theorem c601trll_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trll.values = true := by
  decide +kernel
theorem c601trlr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trlr.values = true := by
  decide +kernel
theorem c601trl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1561623327962) c601trll c601trlr (by decide +kernel) c601trll_closed c601trlr_closed
theorem c601trrl_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trrl.values = true := by
  decide +kernel
theorem c601trrr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trrr.values = true := by
  decide +kernel
theorem c601trr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2247746295247) c601trrl c601trrr (by decide +kernel) c601trrl_closed c601trrr_closed
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 2) c601tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49392155187) c601trl c601trr (by decide +kernel) c601trl_closed c601trr_closed
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 2) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48723064870) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 17036645247
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8c0e330c0f1000030c00c7032
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 17036645267
noncomputable def c603tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf230cb3323cc803100003000c33032
noncomputable def c603tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c33f0cf0e0fcb3f23038cc3
noncomputable def c603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c603tl c603tr
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603tl_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tl.values = true := by
  decide +kernel
theorem c603tr_closed : every (GhostNGram.checkLocal c603M c603S 1) c603tr.values = true := by
  decide +kernel
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c603tl c603tr (by decide +kernel) c603tl_closed c603tr_closed
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 17036645287
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8c32ccc803100003000c33032
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c33f0c0c3cfc8c0e3c38cc3
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 17036645327
noncomputable def c605t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c0ff3c3b3f23038cc33cc8c32ccc8031000030cc0cb0f2
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  decide +kernel
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 17036645347
noncomputable def c606t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c0ff3c3b3f23038cc33cc8c32ccc8031000030cc0cb0f2
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  decide +kernel
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 17036645367
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccb03230c803100003000c30032
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccc33f0cf0ec3cb3f230380c3
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 17036645387
noncomputable def c608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff330cfc33c3b3f230380033cc8c32ccc8031000030cc0cb0f2
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  decide +kernel
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 17036645447
noncomputable def c609t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30c0fff038c323038cc3f3c403133c4f3c000033cfcf3032
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c609t⟩
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  decide +kernel
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 17036645487
noncomputable def c610t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e330f032000033c00c4c32
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  decide +kernel
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 17036645547
noncomputable def c611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff330cfc3303b0f2cfc8f0ecccb03230c8031000033c03c4f32
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  decide +kernel
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 17036645567
noncomputable def c612tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc8c32ccc803100003000cf3032
noncomputable def c612tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c33f0cf0ec3cb3f23038cc3
noncomputable def c612t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c612tl c612tr
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c612t⟩
theorem c612tl_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tl.values = true := by
  decide +kernel
theorem c612tr_closed : every (GhostNGram.checkLocal c612M c612S 1) c612tr.values = true := by
  decide +kernel
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c612tl c612tr (by decide +kernel) c612tl_closed c612tr_closed
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 17036645587
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fccc33f0cf0ecfc8c0e030cf3230cb33200c40000c0033cc0cb0f2
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 17100693207
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0c0ff3c3b3f23038cc33cc8c32ccc830d0000031c0cb0f2
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 17100773207
noncomputable def c615tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5ad603ca2e400580f28b902d603ca2e40004ae2281000000004000001e5710000000008a0400000f2bad
noncomputable def c615tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x72d67aca2e40b59eb28b95ad67aca2e5cb700f28b95b9603ca2e40b700f28b95adc03ca2e40059eb28b9
noncomputable def c615tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1972867377337) c615tlll c615tllr
noncomputable def c615tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2e203d6b29cb88007aca5ba2001eb280b88007aca0016795dc996e60007aca5ae2001eb296e7000071e5adc0001c79cb7000071e000a00012280b700003825b9c0000e09ce70000382000a795d2280058000726
noncomputable def c615tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1573466613945) c615tll c615tlr
noncomputable def c615trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x16001e4ed6b700f593372dc03d64cc0004ae959702dc03c9978000000959702dc03d64cd6b580f57565adc001dd580b580f575672d6001dd59cb880f5aca02d6001dd596b580077565b96001dd59cb580f5756
noncomputable def c615trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5b967ad571d6b59eb55c772d67ad571c0059eb55c75adc03d571dcb700f55c702d67ad571d6e580f55c75ad603d571dcb580f55c7001603d571d6b7000793b72dc001e4ed6e7000793b02d603d571c0b700f55c7
noncomputable def c615tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 49123719483) c615trl c615trr
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1561355836106) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1e5701ea03c80038000), (unpackWindows 10 3 5 0x16e7396e5adc05b96e5b96b5ad605ac0058000), c615t⟩
theorem c615tlll_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tlll.values = true := by
  decide +kernel
theorem c615tllr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tllr.values = true := by
  decide +kernel
theorem c615tll_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1972867377337) c615tlll c615tllr (by decide +kernel) c615tlll_closed c615tllr_closed
theorem c615tlr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tlr.values = true := by
  decide +kernel
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1573466613945) c615tll c615tlr (by decide +kernel) c615tll_closed c615tlr_closed
theorem c615trl_closed : every (GhostNGram.checkLocal c615M c615S 2) c615trl.values = true := by
  decide +kernel
theorem c615trr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615trr.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 2) c615tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 49123719483) c615trl c615trr (by decide +kernel) c615trl_closed c615trr_closed
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 2) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1561355836106) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 17356645327
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc323038cf3f030031000000c3033032
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 17356645527
noncomputable def c617tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a003f37000000022818294003f3720d801f9928000007e76d1b05000fcdc036007e64a00db800079c6c1407e64a14ab800079c000000004000003f3b10082ae0001e71ad801f9928
noncomputable def c617tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2800048a000afced22a0a500003826c1afccab054a5000038203600000e080d6bf32ac16b5afccab060d83f32aa90360fccaaa5ad83f32aa9001afccab060d6bf32ac1
noncomputable def c617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 108405377) c617tll c617tlr
noncomputable def c617trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x6b60003d59a0d8000f5666c2a07e5329ada81f94ca836a07e5329b05000f5666c1400014f8006bf3b826829400014fa0d681f9826035a07e6099ad681f98266c1a07e60980da81f94ca
noncomputable def c617trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ad83f296d78360fca5b5db06bf296d76b5afca5b5e0d6bf296d70360fca5b5c0068007bc3001afca5b5e0a50007bab00000025a5c00067696976c14001eeac0d6bf296d7
noncomputable def c617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57984128366) c617trl c617trr
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1744832550) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x7e7607e40078000), (unpackWindows 11 3 5 0x106c1ad801b06c1b06b5ad681ad001ad82a0a50000), c617t⟩
theorem c617tll_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tll.values = true := by
  decide +kernel
theorem c617tlr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tlr.values = true := by
  decide +kernel
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 108405377) c617tll c617tlr (by decide +kernel) c617tll_closed c617tlr_closed
theorem c617trl_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trl.values = true := by
  decide +kernel
theorem c617trr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617trr.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 2) c617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57984128366) c617trl c617trr (by decide +kernel) c617trl_closed c617trr_closed
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 2) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1744832550) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 17676645227
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc323038cf30f30031000000c0333032
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 17676645267
noncomputable def c619tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c40f3130f33c3cc000c7c3c000f3303c00000003c030f0303cc
noncomputable def c619tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc8f3f2300c830320cfc8ff31ffcc43f3133cc7cf31cfcc40032
noncomputable def c619tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200497) c619tll c619tlr
noncomputable def c619trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf3800f30cf3b33ce3cf3b00ce30338300e0003b000e0033bc0ce
noncomputable def c619trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffff3ffc3fffcfffc0fffc3ffc00ff0c3cf30f3c03fccfff
noncomputable def c619tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c619trl c619trr
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c619t⟩
theorem c619tll_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tll.values = true := by
  decide +kernel
theorem c619tlr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tlr.values = true := by
  decide +kernel
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200497) c619tll c619tlr (by decide +kernel) c619tll_closed c619tlr_closed
theorem c619trl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trl.values = true := by
  decide +kernel
theorem c619trr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619trr.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c619trl c619trr (by decide +kernel) c619trl_closed c619trr_closed
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 17676645287
noncomputable def c620t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc0e33cf03200003cc00c4c32
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c620t⟩
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  decide +kernel
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 17676645327
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff33ccff3303b0f2cfc8f0ecccb03230c83cc000030000c4f32
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 17676645347
noncomputable def c622tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c40f3130f33c3cc000c7c3c000f3303c00000003c030f0303cc
noncomputable def c622tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f2ccfc80032300c83032cfcc4ff3133cc7cf310fcc7ff31
noncomputable def c622tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200497) c622tll c622tlr
noncomputable def c622trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3c03cf33ce3cf3bf3ce3033bc0cefcfcb000e0c03833ce
noncomputable def c622trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffffffffcfff0ffff3fff03fff0fffcc3cc00ffc03fccfff
noncomputable def c622tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12531) c622trl c622trr
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c622t⟩
theorem c622tll_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tll.values = true := by
  decide +kernel
theorem c622tlr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tlr.values = true := by
  decide +kernel
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200497) c622tll c622tlr (by decide +kernel) c622tll_closed c622tlr_closed
theorem c622trl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622trl.values = true := by
  decide +kernel
theorem c622trr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622trr.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12531) c622trl c622trr (by decide +kernel) c622trl_closed c622trr_closed
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 2) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part065
