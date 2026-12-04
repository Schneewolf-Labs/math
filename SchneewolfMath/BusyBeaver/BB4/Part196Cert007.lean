import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c478M : Machine 4 := unpackMachine4 1730319477
noncomputable def c478tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303200fcbc0f10c037300df00f000f1000c30030300f0c0f1
noncomputable def c478tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc33fc00f0c33cf0cf3c00c000fccfc8f3f2fcfc8c00f
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 7 3 2 0x3f3f30fc300), c478t⟩
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tl.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tr.values = true := by
  decide +kernel
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 1730335477
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c4c3df0f7c3c00c3c30c0f00f1
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfffcbc03333f3f230cbc320fc8ff2
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 1730351477
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff00cccf3fc83f2cfcbff230c8c3df0f40f100c303cc3c7c32
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 1) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 1730359477
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fcbc0330c8c3df0f40f100c303cc3c43f2
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 1730399477
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8c3df0f40f100c003cc0f30f1
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333fc03cfc8ff2ffc80cf
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 1813447477
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3203c70f130c8c3c00c003cc0f3c3c
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333cc0ecfc8ff2ffcbc0e
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 1) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 1845447477
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f3f00f1c3c70fc00c303c03f0cfc
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333cc3ecfc8ff2ffcbc3e
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 1) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 1880647477
noncomputable def c485tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3b335cb9000f5cd72e4000333028100015cc0a04003df2ccb901dd9666b0007766b9ac000000000600077000058c72e40002e800000003281
noncomputable def c485tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3d7307173b96002247dcb38000403000e000dc5c003b3307170001966607800066b981e3b960000e08000006538200019814e0807702f962e
noncomputable def c485t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023678708937) c485tl c485tr
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xbe735ce599002f5cd599ad73066617cb00018000), (unpackWindows 4 3 5 0x1dc772c0038000), c485t⟩
theorem c485tl_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tl.values = true := by
  decide +kernel
theorem c485tr_closed : every (GhostNGram.checkLocal c485M c485S 2) c485tr.values = true := by
  decide +kernel
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023678708937) c485tl c485tr (by decide +kernel) c485tl_closed c485tr_closed
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 1986255477
noncomputable def c486t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff0ccccf3fc83f2cfcbff2f3370f1333703c00c3c3003c4c32
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c486t⟩
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 1) c486t.values = true := by
  decide +kernel
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 1986279477
noncomputable def c487t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333fff2cfc8ff2f0ccc323337ccd03c4030f0c303cc3c43f2
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c487t⟩
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 1) c487t.values = true := by
  decide +kernel
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 1986335477
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7c3c00c3c30c0f00f1
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333cff2f0c83f2cfcbff2
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 1) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 1) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 2053447477
noncomputable def c489t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff0ccccf3338ff2ffcbcce0fcb0f130cbc3100c303c03c73f2
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c489t⟩
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 1) c489t.values = true := by
  decide +kernel
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 2059847477
noncomputable def c490tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f200c8c320fc80f100c303cf0c70f1
noncomputable def c490tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fcceffcb00e3338c33
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c490t⟩
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tl.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 1) c490tr.values = true := by
  decide +kernel
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 1) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 2063047477
noncomputable def c491t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333fcceffc8ccef0cf3f230c83f203c4030c0f3c31c3c4ff2
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c491t⟩
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 1) c491t.values = true := by
  decide +kernel
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 2069447477
noncomputable def c492tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3ccccf0f33cfccf3c03c000c3c030300f0333c
noncomputable def c492tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f1fc0c400f13c3c4ff3cf3cf03f3ccfcf3ff3c
noncomputable def c492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53052) c492tll c492tlr
noncomputable def c492trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0ce3cfcbf3f23c33833f23c3cbf0f200fcb33f2
noncomputable def c492trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33c30cf3c33cf033ccf38f3cefcf3bf00f
noncomputable def c492tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c492trl c492trr
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c492t⟩
theorem c492tll_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tll.values = true := by
  decide +kernel
theorem c492tlr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tlr.values = true := by
  decide +kernel
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53052) c492tll c492tlr (by decide +kernel) c492tll_closed c492tlr_closed
theorem c492trl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492trl.values = true := by
  decide +kernel
theorem c492trr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492trr.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c492trl c492trr (by decide +kernel) c492trl_closed c492trr_closed
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 2075847477
noncomputable def c493tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e6b69da70407ace769c13e6b39da70407ada769c10000000ca0407a80b69c100000000600077000058c59d20000a04f9a80b69c1
noncomputable def c493tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xee580b681e00016840e080004ed038200013b42078ee5800038201eb69ce76407a96d39d901eb3b4e7640000065382
noncomputable def c493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32965605849) c493tll c493tlr
noncomputable def c493trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3ced3b56000f69ced5800396d3b5601f25b4ed58003da0ccba000169da079cb38005b2601dc5b418b8003ce73b56
noncomputable def c493trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3da76ac3000e5b42b0c003ced0ac3000f39dab0c07c96d0ab3000f69da199cb38000483000e000dc5c07cced0ab3
noncomputable def c493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33502870358) c493trl c493trr
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82274334) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb4ed39d805b4ed32da769ce739ced02da000140018000), (unpackWindows 6 3 5 0x7c80ee3b96e59c0038000), c493t⟩
theorem c493tll_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tll.values = true := by
  decide +kernel
theorem c493tlr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tlr.values = true := by
  decide +kernel
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32965605849) c493tll c493tlr (by decide +kernel) c493tll_closed c493tlr_closed
theorem c493trl_closed : every (GhostNGram.checkLocal c493M c493S 2) c493trl.values = true := by
  decide +kernel
theorem c493trr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493trr.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33502870358) c493trl c493trr (by decide +kernel) c493trl_closed c493trr_closed
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 2) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82274334) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 2079047477
noncomputable def c494tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c70fccff3c310fc33f000c00f0c3c303c
noncomputable def c494tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff23fc7ff1f3c43f1cfc4c32
noncomputable def c494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c494tll c494tlr
noncomputable def c494trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccfc330ccf333cf38fce333bcce0f3bfce
noncomputable def c494trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfcc3cf0f003f00f0c3ff0f
noncomputable def c494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c494trl c494trr
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c494t⟩
theorem c494tll_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tll.values = true := by
  decide +kernel
theorem c494tlr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tlr.values = true := by
  decide +kernel
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c494tll c494tlr (by decide +kernel) c494tll_closed c494tlr_closed
theorem c494trl_closed : every (GhostNGram.checkLocal c494M c494S 1) c494trl.values = true := by
  decide +kernel
theorem c494trr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494trr.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 1) c494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c494trl c494trr (by decide +kernel) c494trl_closed c494trr_closed
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 1) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 2085447477
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cb0f130cbc3100c303cf0f00f1
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333ccfecfc8ff2ffcbcfe
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 2091847477
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8c32f0c80f100c303cf0c70f1
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333ccfe3fcbff2f0fbcfe
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 2095047477
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc8cf1f3c4c32f0c40f100c3030c0f30f1
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffef0cfc0f0ffb3feffc8cfef3f8ffe
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 2101447477
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff3c3103c73fc00c303c0ff0ffc
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff3fbc33333fff20fcb3f23fc8cfe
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
noncomputable def c499M : Machine 4 := unpackMachine4 2107847477
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff230fb3f230c83f23fcbc3103c70fc00c303ccff30f1
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff0ccccff33f3fe3ffbcfec3f8cfe0ffbffe
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 2111047477
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc8ff2c3c4c320fcb0fcf0c703c00c003c03f00f1
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff33c3cfcf3c0cfc33fcfe30f8cfef0ccccf
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 1) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 2114247477
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff2cfc8ff2f0ccc32f0c80f100c303cc3c43f2
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 2178247477
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3fcbff2f0ccc320fc80f100c303cc3c73f2
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 2325447477
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f3f00f1c3c7c3c00c303c30f0cfc
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fff20fcb3f23fcbc0e
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 2335047477
noncomputable def c504tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc3fc3c3f003fc303f0c33c003f030fc300f033cc3cf3003cc00030c00c0c030c3cc00cf0
noncomputable def c504tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcfc0f3f33cfc333f330fc033f3ccfcf03f3cf3c303f3c03cf3fc0c03c33cf030fc
noncomputable def c504tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53232) c504tlll c504tllr
noncomputable def c504tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c73cf13f3c7ccf1033c4ccf10f3c430f1303c7c0f1f3ff0c3fcf0ff0cffc003c730f1
noncomputable def c504tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3f2ccfc8f3f200fcbfff1cc0c833f2cffc7cff10ffc40ff130fc7c3f133fc4fff1
noncomputable def c504tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c504tlrl c504tlrr
noncomputable def c504tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261372) c504tll c504tlr
noncomputable def c504trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf38c3cef0f3b3cceffc3b30ce00f3b3f0e3c0383f0efffc83ff2cffc8fff2cc038ff0e
noncomputable def c504trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff33cfcccff3303ccfffce3c0cc3f33cff3bcfce0ff380fce3cf3bf3ce33f38ffce
noncomputable def c504trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c504trll c504trlr
noncomputable def c504trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf0f03c3ccf0f30c3cfc0fff03fc30f0f03ccc0ff303f300ff003c300f0303f3c0f
noncomputable def c504trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffcf0ff3cffcf3cf3ffccf0cf3ff3cf0f33cf0cffc33fff0fcfc3cff0f0c33cfccf
noncomputable def c504trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16143) c504trrl c504trrr
noncomputable def c504tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49167) c504trl c504trr
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c504t⟩
theorem c504tlll_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlll.values = true := by
  decide +kernel
theorem c504tllr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tllr.values = true := by
  decide +kernel
theorem c504tll_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53232) c504tlll c504tllr (by decide +kernel) c504tlll_closed c504tllr_closed
theorem c504tlrl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlrl.values = true := by
  decide +kernel
theorem c504tlrr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlrr.values = true := by
  decide +kernel
theorem c504tlr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c504tlrl c504tlrr (by decide +kernel) c504tlrl_closed c504tlrr_closed
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261372) c504tll c504tlr (by decide +kernel) c504tll_closed c504tlr_closed
theorem c504trll_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trll.values = true := by
  decide +kernel
theorem c504trlr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trlr.values = true := by
  decide +kernel
theorem c504trl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c504trll c504trlr (by decide +kernel) c504trll_closed c504trlr_closed
theorem c504trrl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trrl.values = true := by
  decide +kernel
theorem c504trrr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trrr.values = true := by
  decide +kernel
theorem c504trr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16143) c504trrl c504trrr (by decide +kernel) c504trrl_closed c504trrr_closed
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49167) c504trl c504trr (by decide +kernel) c504trl_closed c504trr_closed
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 2357447477
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff0ccccfffcb3f23fcbc3e30c80f1c3c4cfc00c303cf3f03f2
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 2367047477
noncomputable def c506t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff0ccccfffcb3f23fcbc3e30c80f1c3c4cfc00c303cf3f03f2
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c506t⟩
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  decide +kernel
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 2370255477
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fcbc3330c8ccdf3340f100c303cc3c43f2
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 2370279477
noncomputable def c508t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfffcb3f23fcbc3330c8ccdf3340f100c303cc3c43f2
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c508t⟩
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  decide +kernel
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 2370335477
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333cff20fcb3f2ffc8c3233f7cfd03c4030c0f3c3cc3c7c32
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 2453447477
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f1cc0cbcf3c03cf0cf3c003c4033c30cf0c03c000c3c030f00f3c33c
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33cf0cfccf38f0333c03c30cecc33833f2cc3c803f2ccfc833ce
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 2) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 2) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 2469447477
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333ccfe3fcbff2f3f83f230cbc3203c4030c0f3c3cc3c73f2
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 2485447477
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32fff00f1c3c73fc00c303c0ff0ffc
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333ccfecfc8ff2ffcbcfe
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 2498247477
noncomputable def c513t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3fcbff2f0ccc320fc80f100c303cc3c73f2
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c513t⟩
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  decide +kernel
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 1368647497
noncomputable def c514tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f0c3fc30cf0cf3c303f0c3f033fc0c0f0000c0c030333c0c03c
noncomputable def c514tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc43ff10c3c730f10cfc43f31cfcc7333100cc4333103cc400f1
noncomputable def c514tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c514tll c514tlr
noncomputable def c514trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf30f33c333f3b3003cc30c03ce30f380cce033c803f2333380fce
noncomputable def c514trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cfcff3f30cf0f33f3ccf0fc3f3f0fcc03c330fccc3c30cf
noncomputable def c514tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212931) c514trl c514trr
noncomputable def c514t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c514tl c514tr
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c514t⟩
theorem c514tll_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tll.values = true := by
  decide +kernel
theorem c514tlr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tlr.values = true := by
  decide +kernel
theorem c514tl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c514tll c514tlr (by decide +kernel) c514tll_closed c514tlr_closed
theorem c514trl_closed : every (GhostNGram.checkLocal c514M c514S 2) c514trl.values = true := by
  decide +kernel
theorem c514trr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514trr.values = true := by
  decide +kernel
theorem c514tr_closed : every (GhostNGram.checkLocal c514M c514S 2) c514tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212931) c514trl c514trr (by decide +kernel) c514trl_closed c514trr_closed
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 2) c514t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c514tl c514tr (by decide +kernel) c514tl_closed c514tr_closed
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 1400647497
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff100fc80ff10c3c730f10ffc4c3fc33ff0c03c000c0c030303f000f1
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3f3fcfcc33c33cfccf3f3003cc03c0ffe00ff8c3fe33ff830cf
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 2) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 2) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 1413447497
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2c3c4cf1f3c70fcc0c703c00c303003f00f1
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf300cc0ff03f3ce3f3bff2cfc8ff20f3bfce
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 1419847497
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc8cf2f3c4032f3c80f1c3c703c00c3030c0c4cf1
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfff38c03f03c3cecf380ceffc800ec338fce
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 1423047497
noncomputable def c518tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f233c7cf133cb03103c403c00c3030c0f30f1
noncomputable def c518tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff03c0cfc33cfceff383ce3fcbff2cf38c03
noncomputable def c518t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c518tl c518tr
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c518t⟩
theorem c518tl_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tl.values = true := by
  decide +kernel
theorem c518tr_closed : every (GhostNGram.checkLocal c518M c518S 1) c518tr.values = true := by
  decide +kernel
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c518tl c518tr (by decide +kernel) c518tl_closed c518tr_closed
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 1439047497
noncomputable def c519tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c703cc3f33fcc3c03f000c303003c33f0
noncomputable def c519tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbff133cbcf20fc73f1c3c4cf1f3c4ff1
noncomputable def c519tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c519tll c519tlr
noncomputable def c519trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f303cf38fce3fcbff20f3bfce
noncomputable def c519trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfcc3cf0f303fc0f0c3ff0f
noncomputable def c519tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c519trl c519trr
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c519t⟩
theorem c519tll_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tll.values = true := by
  decide +kernel
theorem c519tlr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tlr.values = true := by
  decide +kernel
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c519tll c519tlr (by decide +kernel) c519tll_closed c519tlr_closed
theorem c519trl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519trl.values = true := by
  decide +kernel
theorem c519trr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519trr.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c519trl c519trr (by decide +kernel) c519trl_closed c519trr_closed
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 1445447497
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2c3c4cf1f3c7cfcc0c703c00c303033f00f1
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe300fc0f0ffb3fecfc8ff2ffc8ffe
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 1451847497
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfc8cf2f3c7c32f3c80f1c3c703c00c3030c0c4cf1
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fc03fff8c03f03c3fecff8cfeffcbc3ef3f8ffe
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 1455047497
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf20fc8cf1f3c4cf2c0c40f100c3030c0f30f1
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc03f03cccfcff8ffe3fcbff20ffbffe
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 1467847497
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcbcf1c3c4cf133cb3fcc0c703c00c3030c3f00f1
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf303fc0ff33cffefff83fe3fcbff2cff8c03
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 1471047497
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f2cc3c800f1c03c4f0f100ff303fc000c3c030300f0c031
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fcf33f3c30cfcc33c0fcfccffb3003c0fc8c3f20cff8f00f
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 2) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 2) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 1474247497
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3fcbff2300f0320fc80f100c303cc3c73f2
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 1538247497
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f003ffc8003300c3f2cfc80f100c303cc3c4ff2
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 1666247497
noncomputable def c527t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3fcbff2300f0f10fcb03c00c003c03c73f2
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c527t⟩
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  decide +kernel
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 1730255497
noncomputable def c528t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff2cfc8ff2300c00dc0340f100c303cc3c43f2
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c528t⟩
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  decide +kernel
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 1730271497
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fc8c0300c800dc0340f100c303cc3c43f2
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 1730295497
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30034c33c003c40cf100cc0c03c000c030300f0c0cc3c
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33f30c3cf30c30cfcc00f3c0330c3400cd00fcb3303
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 2) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 2) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 1730335497
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30f7c3dc3c403dc0f4c3cf0f3c3000c0c30c0f00f1
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fff2300fc030fcb3f2c3f4cfdf3f4ff2
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 1730351497
noncomputable def c532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c0f4c3df0f70f100c303c03c403d
noncomputable def c532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333fff20fcb3f23fc8c03
noncomputable def c532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c532tl c532tr
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c532t⟩
theorem c532tl_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tl.values = true := by
  decide +kernel
theorem c532tr_closed : every (GhostNGram.checkLocal c532M c532S 1) c532tr.values = true := by
  decide +kernel
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c532tl c532tr (by decide +kernel) c532tl_closed c532tr_closed
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 1730359497
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff2cfc8ff2300c03dc0f40f100c303cc3c43f2
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 1816647497
noncomputable def c534tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfc4033103cc400f133fc0c03c000c0c0f030fc03031
noncomputable def c534tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cfcc00c330f0fc3c00ce033c803f2300380fce
noncomputable def c534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c534tl c534tr
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0x3300), c534t⟩
theorem c534tl_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tl.values = true := by
  decide +kernel
theorem c534tr_closed : every (GhostNGram.checkLocal c534M c534S 2) c534tr.values = true := by
  decide +kernel
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 2) c534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c534tl c534tr (by decide +kernel) c534tl_closed c534tr_closed
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 1848647497
noncomputable def c535tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff100fc80ff10c3c730f10ffc4c3fc33ff0c03c000c0c030303f000f1
noncomputable def c535tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcfcff3c33cf0c33f30cfccf3ccffecc00cc3fe300f803fe03ffb300f
noncomputable def c535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c535tl c535tr
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c535t⟩
theorem c535tl_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tl.values = true := by
  decide +kernel
theorem c535tr_closed : every (GhostNGram.checkLocal c535M c535S 2) c535tr.values = true := by
  decide +kernel
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 2) c535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c535tl c535tr (by decide +kernel) c535tl_closed c535tr_closed
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 1858247497
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c00fffc8c03c03c3f2cfc80f100c303cc3c4ff2
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 1986255497
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fc8c33f3370f1333703c00c3c3003c43f2
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 1986279497
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccfffcb3f23fc8c33f3370f1333703c00c3c3003c43f2
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 1986295497
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f13334f3cfcf00f1f0f033c00c3c30c0f333c
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccf3f3ccccfffc8c330fcb3f23fcbc33
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 1986335497
noncomputable def c540t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333fff2cfc8ff230cfcfdc3c4cfdf0f0030f0c303c03c43f2
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c540t⟩
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  decide +kernel
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 1986375497
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f13ff3ffc03c43fc00c3c30c0f33fc
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc33333cff2f3f43f2cfcbff2
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 1) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 2053447497
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff33bff23338c33cfcb0f10fcbc3100c303c03c4ff2
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 2059847497
noncomputable def c543t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333ccceffcb00ef33b3f200c83f203c4030c0f3c31c3c4ff2
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c543t⟩
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  decide +kernel
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 2063047497
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccff33bff23338c33cfcb0f10fcbc3100c303c03c4ff2
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 2075847497
noncomputable def c545tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3e6a001676407ace769c101eb69da704000000328100000000600077000058c72d20000a0407a96769c1
noncomputable def c545tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13b420780005a1038200013b40e0807aced39d901ea59ce76407ace739d901eb69ce7640000065382
noncomputable def c545tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32884079065) c545tll c545tlr
noncomputable def c545trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf69ced580039673b56000f39ced5800396cccba000169da078ee58005b2601dc02d98b807c80b3b56
noncomputable def c545trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf69dab0c0039676ac3000f39dab0c07c80b6ab3000e59da198ee58000483000e000dc5c003ced0ac3
noncomputable def c545tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1022180182) c545trl c545trr
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82274334) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x5a769cec59d805b4ed3b4e739ccb3980b39da000140018000), (unpackWindows 5 3 5 0xf901dc772c0038000), c545t⟩
theorem c545tll_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tll.values = true := by
  decide +kernel
theorem c545tlr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tlr.values = true := by
  decide +kernel
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32884079065) c545tll c545tlr (by decide +kernel) c545tll_closed c545tlr_closed
theorem c545trl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trl.values = true := by
  decide +kernel
theorem c545trr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545trr.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1022180182) c545trl c545trr (by decide +kernel) c545trl_closed c545trr_closed
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 2) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82274334) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 2079047497
noncomputable def c546tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c703cc3f33fcc3c03f000c303003c33f0
noncomputable def c546tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcbff10fcb3f20fc73f1c3c4cf1f3c4ff1
noncomputable def c546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c546tll c546tlr
noncomputable def c546trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccc330ccf333cf38fce333bcce0f3bfce
noncomputable def c546trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cf0f303c30fcc3ff0f
noncomputable def c546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c546trl c546trr
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c546t⟩
theorem c546tll_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tll.values = true := by
  decide +kernel
theorem c546tlr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tlr.values = true := by
  decide +kernel
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c546tll c546tlr (by decide +kernel) c546tll_closed c546tlr_closed
theorem c546trl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546trl.values = true := by
  decide +kernel
theorem c546trr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546trr.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c546trl c546trr (by decide +kernel) c546trl_closed c546trr_closed
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 2085447497
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333fcfeffc8cfe30cf3f2c3c43f2f0c4030c0f3c3c03c4ff2
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 1) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 2091847497
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbc320fc80f100c303cf0c70f1
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fcfeffcbc3e33f8c33
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 2095047497
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fc8cf1f3c43f2f0c40f100c3030c0f30f1
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc33f03cccfcff8ffe33fbcfe0ffbffe
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 2101447497
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff3c3103c73fc00c303c0ff0ffc
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc33333ccfecfc8ff2ffcbcfe
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 2107847497
noncomputable def c551tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f23fcbcf1c3c4cf10fcb3fcf0c703c00c3030c3f00f1
noncomputable def c551tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcf303cccff33cffefff83fe33fbcfecff8c33
noncomputable def c551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c551tl c551tr
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c551t⟩
theorem c551tl_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tl.values = true := by
  decide +kernel
theorem c551tr_closed : every (GhostNGram.checkLocal c551M c551S 1) c551tr.values = true := by
  decide +kernel
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c551tl c551tr (by decide +kernel) c551tl_closed c551tr_closed
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 2114247497
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc333fcbff2f0cfc320fc80f100c303cc3c73f2
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 2178247497
noncomputable def c553t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfffc8c33f0cc3f2cfc80f100c303cc3c4ff2
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c553t⟩
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  decide +kernel
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 2328647497
noncomputable def c554tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f0c3fc30cf0cf3c303f0c3f033fc0c0f0000c0c030333c0c03c
noncomputable def c554tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccfc43ff10c3c730f10cfc43f31cfcc7333100cc4333103cc400f1
noncomputable def c554tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53244) c554tll c554tlr
noncomputable def c554trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3cf33f333f3b3033cc3cc03ce30f380cce033c803f2333380fce
noncomputable def c554trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cfcff3f30cf0f33f3ccf0fc3f3f0fcc03c330fccc3c30cf
noncomputable def c554tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c554trl c554trr
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c554t⟩
theorem c554tll_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tll.values = true := by
  decide +kernel
theorem c554tlr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tlr.values = true := by
  decide +kernel
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53244) c554tll c554tlr (by decide +kernel) c554tll_closed c554tlr_closed
theorem c554trl_closed : every (GhostNGram.checkLocal c554M c554S 2) c554trl.values = true := by
  decide +kernel
theorem c554trr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554trr.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 2) c554tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c554trl c554trr (by decide +kernel) c554trl_closed c554trr_closed
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 2) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 2335047497
noncomputable def c555tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333f0cf3c303f00cfc30fc0cff0000c0c030033c0c03c
noncomputable def c555tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff20ffc73ff100fcb30f133ff000f10c3c403f1
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c555tll c555tlr
noncomputable def c555trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc03f3f33ccfcf3ff3cc0cc0f3330f380fce33f383f33
noncomputable def c555trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fcf0cf3f33cf0ff3c3ccfcfc3c30cfcc33f3ccf
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16143) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c555t⟩
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tll.values = true := by
  decide +kernel
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tlr.values = true := by
  decide +kernel
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trl.values = true := by
  decide +kernel
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555trr.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 2) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16143) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 2) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 2360647497
noncomputable def c556tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff100fc80ff10c3c730f10ffc4c3fc33ff0c03c000c0c030303f000f1
noncomputable def c556tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff3f3fcfcc33c33cfccf3f3033cc03c0ffe00ff8c3fe33ff830cf
noncomputable def c556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c556tl c556tr
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c556t⟩
theorem c556tl_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tl.values = true := by
  decide +kernel
theorem c556tr_closed : every (GhostNGram.checkLocal c556M c556S 2) c556tr.values = true := by
  decide +kernel
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 2) c556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c556tl c556tr (by decide +kernel) c556tl_closed c556tr_closed
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 2367047497
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff100fc830f133ff000f1cc3c4c0fc30ff00ff0000c0c030300f00ffc
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcfcff3c33cf0c33f30cfccf3c3ff3cffcf303300ff8c3fe03fcf300f
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 2) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 2) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 2370255497
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fc8c33c3370f1033703c00c003c03c43f2
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 2370279497
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf30ccff2ffc800f0fc80cdc3340f100c303cc3c73f2
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 2370295497
noncomputable def c560tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30334cf3c003c40cf10fcc0c03c000c003300ccc0c33c
noncomputable def c560tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33f33f3cffcc30cfcc0cf30f330f34cfcd00fcb3cf3
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c560t⟩
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tl.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 2) c560tr.values = true := by
  decide +kernel
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 2) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 2370319497
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f34c0cd03334c3cd33cf000f1000c0c03c30cf00cf1
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33f33f3cffcc30cf0fccf30f3cc0cc03330cccf3cf3
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 2) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 2) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 2370335497
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c40fdc3f7c3c00c303c30f00f1
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fff20fcb3f23fc8c33
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 2370375497
noncomputable def c563tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1705812dbc0000e04b6ee0003b6edbb83b9604b6f0007736f358c0000000060000036f318001dc00016320b80000aa4
noncomputable def c563tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x5db799d0000000ca040005e63281000096de675cb836ed5dc5c16dbb6f01cb8012d5dc82e004b57720b836ed5dc
noncomputable def c563tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023736208320) c563tll c563tlr
noncomputable def c563trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6538282e176ddab5cb800096d582e00025b540775db76ad01dc96ddab5cb825b76ad82e096ddab5cb85db76ad
noncomputable def c563trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xee5ddb784f5c1696de0dd705ddb78373b9696de13c003de637173b96000120d70a8000483000e000dc5d7058009837
noncomputable def c563tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 80106370) c563trl c563trr
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31943857837) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5db74b6edbcdb76812d0013798c0018000), (unpackWindows 7 3 5 0x105c1cb800ee5c16772c0038000), c563t⟩
theorem c563tll_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tll.values = true := by
  decide +kernel
theorem c563tlr_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tlr.values = true := by
  decide +kernel
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023736208320) c563tll c563tlr (by decide +kernel) c563tll_closed c563tlr_closed
theorem c563trl_closed : every (GhostNGram.checkLocal c563M c563S 2) c563trl.values = true := by
  decide +kernel
theorem c563trr_closed : every (GhostNGram.checkLocal c563M c563S 2) c563trr.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 2) c563tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 80106370) c563trl c563trr (by decide +kernel) c563trl_closed c563trr_closed
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 2) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31943857837) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 2370391497
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff2cfc8ff230cc0fdc3f40f100c303cc3c43f2
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 2370399497
noncomputable def c565tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3281856004b6b71d5836edadc8560dbb6b7007736f3aa400000000600077000058c85600002a91d58012dadc
noncomputable def c565tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x775db76d501dc96ddb55d5825b76d5856096ddb55d5800096d5000096de6740005db799d01dc0025ab615800096d5
noncomputable def c565tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98996865) c565tll c565tlr
noncomputable def c565trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b0a80098370000dbcd20c0038003717000f79a5c5cee58000483856176ddb54000006538200013494e0ab0a8000483
noncomputable def c565trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xeeaddb784f3baadbb6f0eb0ab6edbc33baa96de13ceea812dbc3ac2b76de0dc003812dbbb000edbb6eeeb0a812dbc3
noncomputable def c565tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2957795620919) c565trl c565trr
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2016585414357) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x5db74b6edbcdb76812dbcd200240018000), (unpackWindows 7 3 5 0x15854eeac2b0756003b80038000), c565t⟩
theorem c565tll_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tll.values = true := by
  decide +kernel
theorem c565tlr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tlr.values = true := by
  decide +kernel
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98996865) c565tll c565tlr (by decide +kernel) c565tll_closed c565tlr_closed
theorem c565trl_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trl.values = true := by
  decide +kernel
theorem c565trr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565trr.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 2) c565tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2957795620919) c565trl c565trr (by decide +kernel) c565trl_closed c565trr_closed
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 2) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2016585414357) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 2456647497
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff1003c433f103cc403310ccc43f3130cf0cff0300f0ccf0000c0c0f030fc0cf3c
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf0fc3c30cfcffcf3cf3ccfcc330fcc0cc0fce33f380cce00fc8c0ce30f3b30f3
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 2) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 2488647497
noncomputable def c567tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc73ff1ccfc730f10cfc40ff1003c4c3fc33ff0c03c000c0c030303f030f1
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff3f3fcf0cf3c30cfcc33f33cfcc0cc0ffe33ff803fe03fc8c0fe30ffb300f
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c567t⟩
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tl.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 2) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 2498247497
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033fff230cf0cfcfcb0f10fcb03c00c003c03c4ff2
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 1282255537
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0fc8ccf0fc73fc03c43cdc3f303c03f03f000c0cf03fc03fc
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 1295071537
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc80ce003c0f100c0cf0c0f03cd
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 1304671537
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff0331c0f333cc3f0cf0cfc333000c3030c3c0ff0
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3ce303cf0f03c83f233c4ff10f340ce
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 1327071537
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cccf0fc80fe0ff80f133c4cf000c3030c0f03cd
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 1282279537
noncomputable def c573tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fc00f303c03f03f000c00f033c0ff0
noncomputable def c573tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3c3cdcff00f10fc43f2
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  decide +kernel
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 1282295537
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3cdcff00f10fcb03cccf0cf000c03303fc30fc
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 1346311537
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf330c3320fc8fc303c70fccff0ff000c0cf0c0f03cd
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 1666311537
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc0cf333cc3f0ff000c00f033c303c
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cfc3333c3f20fc43cd0cc8cc3
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 1730311537
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc373fc03c400dc0f333c00c0cf03fc30fc
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf330cfc3333cc0300c83320fc8f03
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 1858311537
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c0f30fccff03f000c00f033c0ff0
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333ccc30f343320fc8fc3
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 1986311537
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccff30fc33f3cfc3fc303c00c0cf00fc3c3c
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ccf33fccccf0f34332fff00f10fc43f2
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 2306311537
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff30fc0ff0ff000c0cf00fc303c
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333c3f20fc43cd0cc8cf3
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 2370311537
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf33cc3320fc8ff303c70fccff0ff000c0cf0c0f03cd
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 2498311537
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fc03f30fc0ff0ff000c0cf00fc303c
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fccccf0f3c3f20fc43cd0cc8cf3
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 1346319537
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0c0cccf0f340f10fc43f2c3f0ff0c0f0cf000c00f00fc33fc
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 1410319537
noncomputable def c584t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f20fc43cd0c0f0fccff0ff000c0cf0c0f00f1
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c584t⟩
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  decide +kernel
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 1474319537
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c03f203c0c00f1000c030f0300f003cd
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 2) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 1538319537
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fccff303c03f30fc0fc0ff000c00f033c003c
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c00f033cccf0c0c0c30fc43cd0fc83c3
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 1666319537
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f203c43cd0c0f33cc3f0ff000c0cf0c0f33fc
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 1858319537
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf000c3cd0fc8303cff333cc3f0ff000c0cf0c0f00f1
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 1986319537
noncomputable def c589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0f343f20ccf0fccff0ff000c0cf0c0f00f1
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c589t⟩
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  decide +kernel
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 2114319537
noncomputable def c590tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc0f3f003fc003f0000c030f03c3c033f0
noncomputable def c590tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3ff3c3fc33ff3c0fc300f3c03c303f0c3fc
noncomputable def c590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65520) c590tll c590tlr
noncomputable def c590trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc803f20cfc80fcd03fc403cd0cf343fcd
noncomputable def c590trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf0ff3cf0cf03ccc0f0f0c33c33cf
noncomputable def c590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c590trl c590trr
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c590t⟩
theorem c590tll_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tll.values = true := by
  decide +kernel
theorem c590tlr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tlr.values = true := by
  decide +kernel
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65520) c590tll c590tlr (by decide +kernel) c590tll_closed c590tlr_closed
theorem c590trl_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trl.values = true := by
  decide +kernel
theorem c590trr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590trr.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 2) c590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c590trl c590trr (by decide +kernel) c590trl_closed c590trr_closed
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 2) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
