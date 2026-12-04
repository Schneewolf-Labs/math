import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part071
noncomputable def c468M : Machine 4 := unpackMachine4 17427951207
noncomputable def c468tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f73c3d030f4cc3df30f40031cc0c733000000033003cc03303d
noncomputable def c468tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03cc003f300cfc033303cc00c23033b33023c00833023cc0bc0ce
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0x3f30fc300), c468t⟩
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tl.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tr.values = true := by
  decide +kernel
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 2) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 17427991207
noncomputable def c469tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c73331cfcc730f1000c730310000033000fc033c31
noncomputable def c469tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fdcfcf730fdcf3f73c3dcffc7303d030f7333d
noncomputable def c469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209905) c469tll c469tlr
noncomputable def c469trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfce30338ccce30f383f020c0083c020cc0800c2
noncomputable def c469trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f30fcccff3000fcc0f3330ccc33333cccccf3
noncomputable def c469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c469trl c469trr
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212989) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c469t⟩
theorem c469tll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tll.values = true := by
  decide +kernel
theorem c469tlr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlr.values = true := by
  decide +kernel
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209905) c469tll c469tlr (by decide +kernel) c469tll_closed c469tlr_closed
theorem c469trl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trl.values = true := by
  decide +kernel
theorem c469trr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trr.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c469trl c469trr (by decide +kernel) c469trl_closed c469trr_closed
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 2) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212989) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 17431047207
noncomputable def c470tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c2cc3083002cc00800c200cc43331000000031cc0c73331
noncomputable def c470tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfc003f300fc033f03338ccce0f30b3cc230338c033
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c470t⟩
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  decide +kernel
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 17434255207
noncomputable def c471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08c020c0b302c0c4c31000300000c4c0d
noncomputable def c471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f03cf0f300ff0cec308cc2033b033
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c471t⟩
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tl.values = true := by
  decide +kernel
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 1) c471tr.values = true := by
  decide +kernel
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 1) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 17434335207
noncomputable def c472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c08c020c0b302c0c4c310003c0000c4c3d
noncomputable def c472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f03cf0f300ff0cec308cc2033b033
noncomputable def c472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c472tl c472tr
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c472t⟩
theorem c472tl_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tl.values = true := by
  decide +kernel
theorem c472tr_closed : every (GhostNGram.checkLocal c472M c472S 1) c472tr.values = true := by
  decide +kernel
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 1) c472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c472tl c472tr (by decide +kernel) c472tl_closed c472tr_closed
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 17437447207
noncomputable def c473tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xce3f08c0ec308c020308cc23fc4cf1f3c7031000003130c7ff1
noncomputable def c473tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3ff3ff0cfc03fc0ff33fcccf0330ccf3ce33383ce3f38f33
noncomputable def c473t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c473tl c473tr
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c473t⟩
theorem c473tl_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tl.values = true := by
  decide +kernel
theorem c473tr_closed : every (GhostNGram.checkLocal c473M c473S 1) c473tr.values = true := by
  decide +kernel
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 1) c473t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c473tl c473tr (by decide +kernel) c473tl_closed c473tr_closed
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 17459879207
noncomputable def c474tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cd0c0080f0dc3c34cf0d000c700310000033c0ccf033031
noncomputable def c474tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300ff03f3000ff003f303f8c0330030b00c23030803f3
noncomputable def c474t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c474tl c474tr
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c474t⟩
theorem c474tl_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tl.values = true := by
  decide +kernel
theorem c474tr_closed : every (GhostNGram.checkLocal c474M c474S 2) c474tr.values = true := by
  decide +kernel
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 2) c474t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c474tl c474tr (by decide +kernel) c474tl_closed c474tr_closed
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 17459895207
noncomputable def c475tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1ec880b55c97b2355d57240004ad2281000c5acacf40032eb2b3d019f55d64c1ec48000281000000004000005656918019e02d64c00000002281
noncomputable def c475tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xcf616b28db33d8baca36ccf60000483000c0009e5c0034ad279733d85aaeb18cf62eabac600016914c08067800060a33d80016a98067d65664a
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283394) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1595aaba80b595a4bac8b592eab2d5600140010000), (unpackWindows 4 3 5 0x19e67b00030000), c475t⟩
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tl.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tr.values = true := by
  decide +kernel
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 2) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283394) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 17459935207
noncomputable def c476t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc00c2303f8c033cc0c40f3d0000033c0000c43002
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c476t⟩
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  decide +kernel
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 17459959207
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f7f0fd0fcf4ff3dffcf40031cc0c4f3c00000033c0fcf000f3d
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffc0fc33f33cfcff3f3f03f8c033fc00800c2303fbc033
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 17463175207
noncomputable def c478tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff0333c003f033cc0000000cc00f30033c0
noncomputable def c478tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc733f103fc40f31000c7303100cc433f1
noncomputable def c478tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212928) c478tlll c478tllr
noncomputable def c478tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x330830c2cc30b300233ff4300200308c3fd333f403fd33cf4033d30cf40f3d303f40ffd
noncomputable def c478tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c478tll c478tlr
noncomputable def c478trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccffb3cfe0cffb30fe303f830fe0f3fb333ecff0b303e03f0b3cc20cf0b33c20ff0b3f3e
noncomputable def c478trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ffcc3ff03ffcccff33cfcc0ff00ffcc33f300fc033f300cccffe0fffb3ffe000fc0f3f
noncomputable def c478tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c478trl c478trr
noncomputable def c478t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c478tl c478tr
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c478t⟩
theorem c478tlll_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tlll.values = true := by
  decide +kernel
theorem c478tllr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tllr.values = true := by
  decide +kernel
theorem c478tll_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212928) c478tlll c478tllr (by decide +kernel) c478tlll_closed c478tllr_closed
theorem c478tlr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tlr.values = true := by
  decide +kernel
theorem c478tl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c478tll c478tlr (by decide +kernel) c478tll_closed c478tlr_closed
theorem c478trl_closed : every (GhostNGram.checkLocal c478M c478S 2) c478trl.values = true := by
  decide +kernel
theorem c478trr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478trr.values = true := by
  decide +kernel
theorem c478tr_closed : every (GhostNGram.checkLocal c478M c478S 2) c478tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c478trl c478trr (by decide +kernel) c478trl_closed c478trr_closed
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c478tl c478tr (by decide +kernel) c478tl_closed c478tr_closed
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 17466247207
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2030b0c23308c310000031c0c4c02
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff00ff03f03ff0fe3f08c3e03fb033
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 1) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 1) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 17664655207
noncomputable def c480tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc30d0c008033130cc4030d0c30330c00000000c0c03000031
noncomputable def c480tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cfcc033000fcc03f033083cc20030830c2cc30b3cc2
noncomputable def c480t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c480tl c480tr
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c480t⟩
theorem c480tl_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tl.values = true := by
  decide +kernel
theorem c480tr_closed : every (GhostNGram.checkLocal c480M c480S 2) c480tr.values = true := by
  decide +kernel
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c480tl c480tr (by decide +kernel) c480tl_closed c480tr_closed
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 17693463207
noncomputable def c481t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f08c0ec0cc30d30080310000cc003c40c2
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c481t⟩
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 1) c481t.values = true := by
  decide +kernel
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 17699863207
noncomputable def c482tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3008c0d0c3730d00c70310003c0033000f1
noncomputable def c482tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc0cc03fc0ff3c2c308cc20f08c3e
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c482t⟩
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tl.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 1) c482tr.values = true := by
  decide +kernel
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 1) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 17725463207
noncomputable def c483t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0ff0f08c3ec0cc30d30080310000cc003c40c2
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c483t⟩
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 1) c483t.values = true := by
  decide +kernel
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 17664671207
noncomputable def c484t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c2c0cc30d0000cc000c4c02
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c484t⟩
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 1) c484t.values = true := by
  decide +kernel
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
noncomputable def c485M : Machine 4 := unpackMachine4 17725479207
noncomputable def c485t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303fc003f03cfcc0330cf0b303e003cc00c200c343002000c400000c30003c003cc40cc2
noncomputable def c485S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 3 3 2 0x3300), c485t⟩
theorem c485t_closed : every (GhostNGram.checkLocal c485M c485S 2) c485t.values = true := by
  decide +kernel
noncomputable def c485 : VerifiedNonhalting4 := ⟨c485M,
  GhostNGram.check_neverHalts c485M c485S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c485t_closed)⟩
noncomputable def c486M : Machine 4 := unpackMachine4 17664695207
noncomputable def c486tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf008330200c340f0d0c00833c00ff0030c0000000c000f3000031
noncomputable def c486tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fcccf330fcccff330ccccf3300308c033330ccc0f3
noncomputable def c486t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c486tl c486tr
noncomputable def c486S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c486t⟩
theorem c486tl_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tl.values = true := by
  decide +kernel
theorem c486tr_closed : every (GhostNGram.checkLocal c486M c486S 2) c486tr.values = true := by
  decide +kernel
theorem c486t_closed : every (GhostNGram.checkLocal c486M c486S 2) c486t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c486tl c486tr (by decide +kernel) c486tl_closed c486tr_closed
noncomputable def c486 : VerifiedNonhalting4 := ⟨c486M,
  GhostNGram.check_neverHalts c486M c486S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c486t_closed)⟩
noncomputable def c487M : Machine 4 := unpackMachine4 17664703207
noncomputable def c487tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf008330200c340f0d0c0083fc0000c43cc00000030c00cf000c31
noncomputable def c487tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030fcccf330fcccff330ccccf3300308c033330ccc0f3
noncomputable def c487t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c487tl c487tr
noncomputable def c487S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c487t⟩
theorem c487tl_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tl.values = true := by
  decide +kernel
theorem c487tr_closed : every (GhostNGram.checkLocal c487M c487S 2) c487tr.values = true := by
  decide +kernel
theorem c487t_closed : every (GhostNGram.checkLocal c487M c487S 2) c487t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c487tl c487tr (by decide +kernel) c487tl_closed c487tr_closed
noncomputable def c487 : VerifiedNonhalting4 := ⟨c487M,
  GhostNGram.check_neverHalts c487M c487S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c487t_closed)⟩
noncomputable def c488M : Machine 4 := unpackMachine4 17664711207
noncomputable def c488tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30083c020c008030d30c373002000c43cc0cf30330c00000030c0033000331
noncomputable def c488tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc003f00cccc333300fc3cc2cf30b30c20030830c203308c033
noncomputable def c488t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c488tl c488tr
noncomputable def c488S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c488t⟩
theorem c488tl_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tl.values = true := by
  decide +kernel
theorem c488tr_closed : every (GhostNGram.checkLocal c488M c488S 2) c488tr.values = true := by
  decide +kernel
theorem c488t_closed : every (GhostNGram.checkLocal c488M c488S 2) c488t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c488tl c488tr (by decide +kernel) c488tl_closed c488tr_closed
noncomputable def c488 : VerifiedNonhalting4 := ⟨c488M,
  GhostNGram.check_neverHalts c488M c488S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c488t_closed)⟩
noncomputable def c489M : Machine 4 := unpackMachine4 17664719227
noncomputable def c489tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x680d62271b0681c009614884ca7cd34d6161329f009358584ca7c934d616001a025889c6c1904cd34d60a06413009358281904c934d60a000006226d818000000000080000006226c2000064c000960a000066226e04c
noncomputable def c489tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1b085180800006d81460219328d35889f401a035850f7119328935889f400000021460200640d358893400060096224d0064093588934000089b085011a070d35852200000000085010000226d8140401a025850f71
noncomputable def c489tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 114470086382728) c489tll c489tlr
noncomputable def c489trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1a26d84c5c000025889b1b0001800024c5d329f34d6168a193280000240c000689b093174ca7c02585a2801936226ca6200019850f4208641324d60a520064d889b2828641300960a521904cd3582949329f24d6168a
noncomputable def c489trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x64ca25889f6f19328d6227dbd04ca34d34d6341328934d358ca7d624d34d6329f58d34d358ca7d600024d6341328024d358c000635889b430064096144cfc01903585133f413280009358ca7d600934d63
noncomputable def c489tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1731769965355) c489trl c489trr
noncomputable def c489t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1730871822858) c489tl c489tr
noncomputable def c489S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 6 0x3588896226226e26d834d60935800960d61425850d34d24d34024d0002626c2000080000), (unpackWindows 8 3 6 0x681329f1904c01930064064ca000180000), c489t⟩
theorem c489tll_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tll.values = true := by
  decide +kernel
theorem c489tlr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tlr.values = true := by
  decide +kernel
theorem c489tl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 114470086382728) c489tll c489tlr (by decide +kernel) c489tll_closed c489tlr_closed
theorem c489trl_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trl.values = true := by
  decide +kernel
theorem c489trr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489trr.values = true := by
  decide +kernel
theorem c489tr_closed : every (GhostNGram.checkLocal c489M c489S 2) c489tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1731769965355) c489trl c489trr (by decide +kernel) c489trl_closed c489trr_closed
theorem c489t_closed : every (GhostNGram.checkLocal c489M c489S 2) c489t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1730871822858) c489tl c489tr (by decide +kernel) c489tl_closed c489tr_closed
noncomputable def c489 : VerifiedNonhalting4 := ⟨c489M,
  GhostNGram.check_neverHalts c489M c489S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c489t_closed)⟩
noncomputable def c490M : Machine 4 := unpackMachine4 17664719247
noncomputable def c490tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1a3d614040000000085010000206421405129d3565564844a75654d5921129d2565564844a7555955921129d34d3564844a74024d5921129d24d3564800644000958a00000000002000000168190800000081a3d6180001968197911129d54d35648
noncomputable def c490tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1129d3568126a00646068f2969129d2568126a006440000282800006421460200000f585180801915a064a0a19129655681d4644a34d5a07519129535681d4019e55681a650067895a06994019e35681a6519128935681d4000000214602
noncomputable def c490tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 25779609669) c490tll c490tlr
noncomputable def c490trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xa75200934d5b19129681a74fca75200024d5b00644d5a064ac000668f591170000095a0646c01915568192b000180002445d129d59559282191280000240d129d34d5928244a7402564a09129d24d5928244a7553564a08000681909117
noncomputable def c490trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0xa7525955958329d48d356560ca75254d5958329d480256560c644a55681d6700019681a3deca75224d595831912895a0759ca75235654d5b29d495595356ca75259534d5b29d48d34d356ca75254d34d5b29d489595356c644a35681d67
noncomputable def c490tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183971246984539) c490trl c490trr
noncomputable def c490t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301941928759914) c490tl c490tr
noncomputable def c490S : GhostNGram.Certificate 4 := ⟨(unpackWindows 24 3 6 0x55680d5a025681681a5a065655668f59535634d58935600959559535654959581a3d654d54d34d34d24d34024d000260642000080000), (unpackWindows 5 3 6 0x1129d00644644a000180000), c490t⟩
theorem c490tll_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tll.values = true := by
  decide +kernel
theorem c490tlr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tlr.values = true := by
  decide +kernel
theorem c490tl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 25779609669) c490tll c490tlr (by decide +kernel) c490tll_closed c490tlr_closed
theorem c490trl_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trl.values = true := by
  decide +kernel
theorem c490trr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490trr.values = true := by
  decide +kernel
theorem c490tr_closed : every (GhostNGram.checkLocal c490M c490S 2) c490tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183971246984539) c490trl c490trr (by decide +kernel) c490trl_closed c490trr_closed
theorem c490t_closed : every (GhostNGram.checkLocal c490M c490S 2) c490t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301941928759914) c490tl c490tr (by decide +kernel) c490tl_closed c490tr_closed
noncomputable def c490 : VerifiedNonhalting4 := ⟨c490M,
  GhostNGram.check_neverHalts c490M c490S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c490t_closed)⟩
noncomputable def c491M : Machine 4 := unpackMachine4 17664719287
noncomputable def c491tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x22810001cb88a062acb5ada488ab296b6920daca5ada4836b2d6b69200035397d448ab204b6920000538fa1800000000400000539710001a200268a0dac812da48
noncomputable def c491tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1a34e3d54a2ac81349720000fa14c08068800050a01a34e5d42806d35b4e6500000114c0806d25b4e65000c04d3914d1525b4e653454d6d39940005c45302
noncomputable def c491tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 119489153) c491tll c491tlr
noncomputable def c491trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x34549a732fcd15369ccbf000dc7d225c000269cb9b01a2da72eacd150000483000c000a25e2acb5b49728ab296d25c8daca5b497236b2d6d25c800372e2897
noncomputable def c491trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b4da7337c003369c7eb34549a7337c06d269ccdf3454da7337f59925ad6d35664d6b5b4f599012d6d3d6640025b4d599012d6d3566496b5b4f59935ad6d3
noncomputable def c491tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1484179674835) c491trl c491trr
noncomputable def c491t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939659577714) c491tl c491tr
noncomputable def c491S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xda7134e5397e3e8d6d12da0134a71ed6b52d6812d0013cb880010000), (unpackWindows 7 3 5 0x368dacc55901a268a80030000), c491t⟩
theorem c491tll_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tll.values = true := by
  decide +kernel
theorem c491tlr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tlr.values = true := by
  decide +kernel
theorem c491tl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 119489153) c491tll c491tlr (by decide +kernel) c491tll_closed c491tlr_closed
theorem c491trl_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trl.values = true := by
  decide +kernel
theorem c491trr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491trr.values = true := by
  decide +kernel
theorem c491tr_closed : every (GhostNGram.checkLocal c491M c491S 2) c491tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1484179674835) c491trl c491trr (by decide +kernel) c491trl_closed c491trr_closed
theorem c491t_closed : every (GhostNGram.checkLocal c491M c491S 2) c491t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939659577714) c491tl c491tr (by decide +kernel) c491tl_closed c491tr_closed
noncomputable def c491 : VerifiedNonhalting4 := ⟨c491M,
  GhostNGram.check_neverHalts c491M c491S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c491t_closed)⟩
noncomputable def c492M : Machine 4 := unpackMachine4 17664719327
noncomputable def c492tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8ab377b692000000022818ab296b69222acb5ada488ab2f6b6920068f2efa28000d4e5f51000072faa1800000000400000539710001a200268a22ac812da48
noncomputable def c492tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x68800050a01a34e5d428000004530200017114c080006a85302345496d3994d1535b4e6500017d50a040030134e45000d77d3914d153db4e65
noncomputable def c492tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 120464001) c492tll c492tlr
noncomputable def c492trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x269cb9b0000fa72e6c0030002897000dcb8a25c0035f548978ab2f6d25ca2acddf49728ab204d25ca2aca5b49728ab2d6d25c8d150000483
noncomputable def c492trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd153e9ccdf34554e5dfad59972ef6d334549a7337cd15369ccdf5664d6b5b4d5993dad6d356640025b4d599012d6d3566496b5b4d5995ded6d3
noncomputable def c492tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28108770219) c492trl c492trr
noncomputable def c492t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28172068178) c492tl c492tr
noncomputable def c492S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x3e9c6d389a7397d5397bea977d1eda35b44b6804d3977dded7b5ad6b52d6812d0013cb880010000), (unpackWindows 5 3 5 0x455901a268a80030000), c492t⟩
theorem c492tll_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tll.values = true := by
  decide +kernel
theorem c492tlr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tlr.values = true := by
  decide +kernel
theorem c492tl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 120464001) c492tll c492tlr (by decide +kernel) c492tll_closed c492tlr_closed
theorem c492trl_closed : every (GhostNGram.checkLocal c492M c492S 2) c492trl.values = true := by
  decide +kernel
theorem c492trr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492trr.values = true := by
  decide +kernel
theorem c492tr_closed : every (GhostNGram.checkLocal c492M c492S 2) c492tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28108770219) c492trl c492trr (by decide +kernel) c492trl_closed c492trr_closed
theorem c492t_closed : every (GhostNGram.checkLocal c492M c492S 2) c492t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28172068178) c492tl c492tr (by decide +kernel) c492tl_closed c492tr_closed
noncomputable def c492 : VerifiedNonhalting4 := ⟨c492M,
  GhostNGram.check_neverHalts c492M c492S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c492t_closed)⟩
noncomputable def c493M : Machine 4 := unpackMachine4 17664719347
noncomputable def c493tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x8a040007b222818bb696b69222adb5ada488bb6d6b69222ad812da488bb604b69200688009a280000000040000053d9100000d4f679122ada5ada48
noncomputable def c493tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x68d3d950a01a34f65dc8000644530200019e5cc08068800050a3454d6d3db4d1735b4f6d000c04d3d14d1525b4f6d345c96d3db40000045302
noncomputable def c493tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 129223577) c493tll c493tlr
noncomputable def c493trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1a2da7b2ed5b900096d3000dec8a25c000269ec9b01a2da7b2ae2edb5b497a3454000120e2eda5b497a8bb604d25ea2ada5b497a8ab6d6d25e80030002897
noncomputable def c493trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xd15369ede7345cda7b79c0037b3c8df34549a7b79cd17269ede776e496b5b4d5b935ad6d356e404b5b4ddb9012d6d356e496b5b4ddb935ad6d3
noncomputable def c493tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2042525423315) c493trl c493trr
noncomputable def c493t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2383037024634) c493tl c493tr
noncomputable def c493S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x1b4f269ef6794f65ada25b40268d6b52d6812d0013ec880010000), (unpackWindows 7 3 5 0x1176e2ad80d1345c68a80030000), c493t⟩
theorem c493tll_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tll.values = true := by
  decide +kernel
theorem c493tlr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tlr.values = true := by
  decide +kernel
theorem c493tl_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 129223577) c493tll c493tlr (by decide +kernel) c493tll_closed c493tlr_closed
theorem c493trl_closed : every (GhostNGram.checkLocal c493M c493S 2) c493trl.values = true := by
  decide +kernel
theorem c493trr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493trr.values = true := by
  decide +kernel
theorem c493tr_closed : every (GhostNGram.checkLocal c493M c493S 2) c493tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2042525423315) c493trl c493trr (by decide +kernel) c493trl_closed c493trr_closed
theorem c493t_closed : every (GhostNGram.checkLocal c493M c493S 2) c493t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2383037024634) c493tl c493tr (by decide +kernel) c493tl_closed c493tr_closed
noncomputable def c493 : VerifiedNonhalting4 := ⟨c493M,
  GhostNGram.check_neverHalts c493M c493S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c493t_closed)⟩
noncomputable def c494M : Machine 4 := unpackMachine4 17664719387
noncomputable def c494tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22aca5ada48000d4e5f5122ac812da48cbb204b69200688009a28000000004000005f5710000014e5c4000035f57d44
noncomputable def c494tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x228134554e5f5915975397d64765d4e5f5915975f57d648ab2d6b69232ecb5ada4834557d5f591d975f57d64
noncomputable def c494tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3499498330696) c494tlll c494tllr
noncomputable def c494tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x453023454d6d399559735b4e65765cd6d399559725b4e650001cb88a040030134e45345496d3995d9725b4e65
noncomputable def c494tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32ec81349728ab34e5ddab2ecd39776a8ab204d25ca2acdf5776a01a20001428068df5750a01a34e5d42b2ecdf5776a
noncomputable def c494tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96752386) c494tlrl c494tlrr
noncomputable def c494tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 112075393) c494tll c494tlr
noncomputable def c494trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x72fab9b000dab8a25c00372e28970001abeae6cd150000483cbb296d25ca2acb5b4972cbb2d6d25c80030002897
noncomputable def c494trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32ecb69cbbb8ab3cbeaeef2ecf2fabbb8ab2da72eee2aceafabbb01a3abeaeac068f2fabab01a2da72eaf2eceafabbb
noncomputable def c494trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 40487835) c494trll c494trlr
noncomputable def c494trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15976afacdf5664d6b5b4dd9935ad6d33455abeb37d59925ad6d376640025b4d599012d6d3766404b5b4dd9925ad6d3
noncomputable def c494trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1d97369ccdf765c9a7337cd15369ccdf565cda7337cd15269ccdf3455cbeb37d59772facdf765dcbeb37d597269ccdf
noncomputable def c494trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2033510755551) c494trrl c494trrr
noncomputable def c494tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1484179674835) c494trl c494trr
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382806862194) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 17 3 5 0x369c4d39cbeb57d5397beaed6d12da01346b5a96b40968009e5c5ab880010000), (unpackWindows 8 3 5 0xcbb31564068bb2e565c68a80030000), c494t⟩
theorem c494tlll_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tlll.values = true := by
  decide +kernel
theorem c494tllr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tllr.values = true := by
  decide +kernel
theorem c494tll_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3499498330696) c494tlll c494tllr (by decide +kernel) c494tlll_closed c494tllr_closed
theorem c494tlrl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tlrl.values = true := by
  decide +kernel
theorem c494tlrr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tlrr.values = true := by
  decide +kernel
theorem c494tlr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96752386) c494tlrl c494tlrr (by decide +kernel) c494tlrl_closed c494tlrr_closed
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 112075393) c494tll c494tlr (by decide +kernel) c494tll_closed c494tlr_closed
theorem c494trll_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trll.values = true := by
  decide +kernel
theorem c494trlr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trlr.values = true := by
  decide +kernel
theorem c494trl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 40487835) c494trll c494trlr (by decide +kernel) c494trll_closed c494trlr_closed
theorem c494trrl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trrl.values = true := by
  decide +kernel
theorem c494trrr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trrr.values = true := by
  decide +kernel
theorem c494trr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2033510755551) c494trrl c494trrr (by decide +kernel) c494trrl_closed c494trrr_closed
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1484179674835) c494trl c494trr (by decide +kernel) c494trl_closed c494trr_closed
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 2) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382806862194) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 17664719427
noncomputable def c495tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1a135889d6c1a174025852200191358358584ca7d834d616001912583585800684962275b1329f009358584ca7c934d6160019300025828000000000080000006226c20000019889b8531329f34d35858
noncomputable def c495tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x6c2146020064c0000282864ca34d6227d00684d61439d464ca24d6227d0000000851808000660d6224500018025889340000000085011a174d3585220685d60d614880000226c2140401a125850e75
noncomputable def c495tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 114749259256968) c495tll c495tlr
noncomputable def c495trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x19335889b2b191580258354c000025889b1b0001800024c5c000689b0931700000d6226c6d329f34d6168a4ca7d83585a29329f0096168a00644961458e801913585163a4ca7c93585a2864ca00000903
noncomputable def c495trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 12 0x19328d6227dbc00066143918729f58960d358ca7d635834d631932896227dbca7d624d34d6329f58d34d358ca7d600024d6319158d358354c645660d60d5329f58024d358ca7d660d34d63
noncomputable def c495tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 110321147972947) c495trl c495trr
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1732518529546) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 6 0xd62225889889b60d60d35824d60025835850961435834960d60d34d34d24d34024d0002626c2000080000), (unpackWindows 7 3 6 0x1a14ca7c01930064464ca000180000), c495t⟩
theorem c495tll_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tll.values = true := by
  decide +kernel
theorem c495tlr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tlr.values = true := by
  decide +kernel
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 114749259256968) c495tll c495tlr (by decide +kernel) c495tll_closed c495tlr_closed
theorem c495trl_closed : every (GhostNGram.checkLocal c495M c495S 2) c495trl.values = true := by
  decide +kernel
theorem c495trr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495trr.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 2) c495tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 110321147972947) c495trl c495trr (by decide +kernel) c495trl_closed c495trr_closed
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 2) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1732518529546) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 17664719447
noncomputable def c496tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x214040000819085010063cd5955921129d595356480063c95955920018f5565564844a74d34d5921129d0093564844a74934d5920019100025628000000000080000005a0642000001968197d11129d54d35648
noncomputable def c496tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x63cd5a049a8018f5568126a00645681928280000642146020064400002828018f2568126a19129535681d4644a24d5a07519128d35681d4019f35681a650001802568114019f25681a650067d55a06994000000214602
noncomputable def c496tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 27268587581) c496tll c496tlr
noncomputable def c496trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x29d48934d356ca75234d34d5b29d480009356c00005568191b00644d5a064aca75200934d5b0001a0642445c644a00000903000180002445d129d54d5928244a7493564a09129d34d5928244a7565564a0800002568191b
noncomputable def c496trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x63d254d5958318f496556560c63d224d5958300019681a3dfc63d20095958318f48d356560c644a25681d6719128d5a0759ca75235654d5b29d49654d356ca75225654d5b29d495595356c644a55681d67
noncomputable def c496tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 183972052290907) c496trl c496trr
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 301940505678466) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 6 0x155a03568095a05a065655654d58d35624d58025655654d59525655654d54d34d34d24d34024d000260642000080000), (unpackWindows 6 3 6 0x44a7401910063c644a000180000), c496t⟩
theorem c496tll_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tll.values = true := by
  decide +kernel
theorem c496tlr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tlr.values = true := by
  decide +kernel
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 27268587581) c496tll c496tlr (by decide +kernel) c496tll_closed c496tlr_closed
theorem c496trl_closed : every (GhostNGram.checkLocal c496M c496S 2) c496trl.values = true := by
  decide +kernel
theorem c496trr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496trr.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 2) c496tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 183972052290907) c496trl c496trr (by decide +kernel) c496trl_closed c496trr_closed
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 2) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 301940505678466) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 17664719487
noncomputable def c497tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xdbcb5ada4800000008a04067b5ada488ab296b6920dbca5ada488ab2d6b69222ac812da4836f204b69200688009a28000000004000005397100000d4e5f710067a5ada48
noncomputable def c497tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xdbc8134972019e96d25c8068d39750a00017114c08068800050a8ab204d25c8d1535b4e6501b6d6d3994d1525b4e65000cd6d38f40030134e4501b696d39940000045302
noncomputable def c497tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 120464001) c497tll c497tlr
noncomputable def c497trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x379900096d333e404b5b4c068b69cbab00009a72e6c000369cb9b56640025b4cd150000483000c000a25e2acb5b497236f296d25c8067b5b497236f2d6d25c800372e2897
noncomputable def c497trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1b6da7337c003369c7ef34549a7337c06da69ccdf3454da7337ccf935ad6d35664d6b5b4d59925ad6d3de6404b5b4ccf925ad6d3de6496b5b4f79935ad6d3
noncomputable def c497tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1484180870867) c497trl c497trr
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2382806862194) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x369c4d394e5dada25b40268d6b52d6812d0013cb880010000), (unpackWindows 8 3 5 0x1b66de62ac80d1019e68a80030000), c497t⟩
theorem c497tll_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tll.values = true := by
  decide +kernel
theorem c497tlr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tlr.values = true := by
  decide +kernel
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 120464001) c497tll c497tlr (by decide +kernel) c497tll_closed c497tlr_closed
theorem c497trl_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trl.values = true := by
  decide +kernel
theorem c497trr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497trr.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 2) c497tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1484180870867) c497trl c497trr (by decide +kernel) c497trl_closed c497trr_closed
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 2) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2382806862194) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 17664735207
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0c2c0cc33d0000cc000c4c02
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 17683943207
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33d03cf433f10c3c43cf10ffc43fc0000c430c0000000f000f3000c31
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f33cccc3f333fcc0fce300cc00c20f0083f0200f38cc33
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 17725543207
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf083fc20c00800c2033080f310c3c40fc00000030c0000c4033d
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3ff33ffc003f03cfcc0ffcfff8c033cc3f803feccff80ff3
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 17664751207
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fccc2030b0c2c0cc33dccf40310000cc0c0c4c02
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 17664759227
noncomputable def c502t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cc03f30080c2c0cc3cc00c400c0000cc0033033d
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c502t⟩
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  decide +kernel
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 17664759247
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3dfcf433d00c7031ccf73cc3f33cc00000cc00f33fcc
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x303f30ffcf3c0cccf300ff0c2330bc02c3f4c02030bcc2
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 1) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 17664759327
noncomputable def c504tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30020f008033d000c40c3103cf43fc000f3030c0000000f000f3000fcc
noncomputable def c504tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f0cfcccff30ffcc30f30f3cccc3300308c03333cccc3f3
noncomputable def c504t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16130) c504tl c504tr
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c504t⟩
theorem c504tl_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tl.values = true := by
  decide +kernel
theorem c504tr_closed : every (GhostNGram.checkLocal c504M c504S 2) c504tr.values = true := by
  decide +kernel
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 2) c504t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16130) c504tl c504tr (by decide +kernel) c504tl_closed c504tr_closed
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 17664759427
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc00c7cfc0ff0ffcf303c3c0003c003300cfc
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf300ff033f0cccf3fcf4c02f0f433d3cf40c2
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 17664759447
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf40310cf4f3d0ff0ffc0000cc0f303ffc
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f33cfcf300fc0c2f3f4c02f00b033
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part071
