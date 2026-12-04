import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part108
noncomputable def c495M : Machine 4 := unpackMachine4 23759024817
noncomputable def c495tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb0fd03cb0f2c30403d00c0c3003040fd
noncomputable def c495tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0fcccef33b033ffc8c0e0fcb3f23fcbc0e
noncomputable def c495t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c495tl c495tr
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c495t⟩
theorem c495tl_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tl.values = true := by
  decide +kernel
theorem c495tr_closed : every (GhostNGram.checkLocal c495M c495S 1) c495tr.values = true := by
  decide +kernel
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 1) c495t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c495tl c495tr (by decide +kernel) c495tl_closed c495tr_closed
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 8911024817
noncomputable def c496t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfccff3c3cf033cccccf3303833d03c80c100c033000f4f0e
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c496t⟩
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  decide +kernel
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 21711024817
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c803d03f43fd3fc00c100c0cf00fc03c1
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ffc0ff0ff0fff0333038cce3f38cf3
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 725424897
noncomputable def c498tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fd3c300c1c304c0c0c3000c00c0c30c03330c
noncomputable def c498tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf0f3f338033c0ccff230383f203cb0f2cfc8cce
noncomputable def c498t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c498tl c498tr
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c498t⟩
theorem c498tl_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tl.values = true := by
  decide +kernel
theorem c498tr_closed : every (GhostNGram.checkLocal c498M c498S 1) c498tr.values = true := by
  decide +kernel
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c498tl c498tr (by decide +kernel) c498tl_closed c498tr_closed
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 725425097
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dffc003c0307f3000c3c300cc3cf0
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccc3ce30ccc0e33f4ffd03c8f0e
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 1) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 1) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 1317424897
noncomputable def c500t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fec03cc3e03cb0f20ffb0c100f4ccc00c3c300304cfd
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c500t⟩
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 1) c500t.values = true := by
  decide +kernel
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 2597424897
noncomputable def c501t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcffb00f30f80f2c3c83fe00f40c1c304ccc00c3c300004cfd
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c501t⟩
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  decide +kernel
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 3877424897
noncomputable def c502tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc803d33f7cfdf3300c100c3c3033330c1
noncomputable def c502tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300fcff8ffefff8c3ef0c80f2c3c83fe
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c502t⟩
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tl.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 1) c502tr.values = true := by
  decide +kernel
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 1) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 8997424897
noncomputable def c503t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03c3fecffb0f233f40f230fb0c130040c10004030f0c0cccc00403d
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c503t⟩
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 1) c503t.values = true := by
  decide +kernel
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 10277424897
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cffefff8c3ef0c80f20ffbcfd00f4cfdf330030f0c0ccc0304c32
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 15397424897
noncomputable def c505t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc3fecffb0f233f40f230fb0c130040c10004030f0c0cccc00403d
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c505t⟩
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  decide +kernel
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 16677424897
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdc30403d33f7ccc00c3c3033300c1
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303fcff8ffefff8c3ef0c80f2c3c83fe
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 20517424897
noncomputable def c507tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cc3cfc03ff03ffc0f0f0000c0f0300c3c033f0
noncomputable def c507tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff4003d0c3f4ffcc0cf30f3cc0ff3000c1
noncomputable def c507tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c507tll c507tlr
noncomputable def c507trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff803fe0cff80ff203ff43ffd003c8303e
noncomputable def c507trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fffc3ff33fffc0ff300ffc03f303fcc3ff
noncomputable def c507tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16382) c507trl c507trr
noncomputable def c507t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c507tl c507tr
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c507t⟩
theorem c507tll_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tll.values = true := by
  decide +kernel
theorem c507tlr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tlr.values = true := by
  decide +kernel
theorem c507tl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c507tll c507tlr (by decide +kernel) c507tll_closed c507tlr_closed
theorem c507trl_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trl.values = true := by
  decide +kernel
theorem c507trr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507trr.values = true := by
  decide +kernel
theorem c507tr_closed : every (GhostNGram.checkLocal c507M c507S 2) c507tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16382) c507trl c507trr (by decide +kernel) c507trl_closed c507trr_closed
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 2) c507t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c507tl c507tr (by decide +kernel) c507tl_closed c507tr_closed
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 21797424897
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7cc100f703df3300c100c3c303330cc1
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303f0ff8ffefff8c3e03c8cf2f3cbc3e
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 23077424897
noncomputable def c509tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f403d33f7ccc00c3c3033300c1
noncomputable def c509tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcffefffbc3e33cbcf230f83fe
noncomputable def c509t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c509tl c509tr
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c509t⟩
theorem c509tl_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tl.values = true := by
  decide +kernel
theorem c509tr_closed : every (GhostNGram.checkLocal c509M c509S 1) c509tr.values = true := by
  decide +kernel
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c509tl c509tr (by decide +kernel) c509tl_closed c509tr_closed
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 7717424997
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304ccc3f33cf000c3c30fcc3ff0
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cf3e0ff80f20cf4cfd3ff4c3e
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 1317425097
noncomputable def c511tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f4cc1f30403d33f3cfc00c3030f0c00c1
noncomputable def c511tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c3fe3ffbffef3c8c3ef3f40f233cbc3e
noncomputable def c511t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c511tl c511tr
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c511t⟩
theorem c511tl_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tl.values = true := by
  decide +kernel
theorem c511tr_closed : every (GhostNGram.checkLocal c511M c511S 1) c511tr.values = true := by
  decide +kernel
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c511tl c511tr (by decide +kernel) c511tl_closed c511tr_closed
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 2597425097
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc0040c1c307cfc00c3c3033f0001
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fcff8ffefff8c3ef3f40f2c3c83fe
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 3877425097
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c803d33f7cfdf3f00c100c3c3033f30c1
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fcff8ffefff8c3ef0c80f2c3c83fe
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 10277425097
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c0f230f83fe030403d00c3c3033f0cfd
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 14117425097
noncomputable def c515t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc3f0ff80f230f8ffe33f40c100f4cfc00c3c30f3f3cfd
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c515t⟩
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  decide +kernel
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 15397425097
noncomputable def c516tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf7c0103070c1f3f000100c3c3033f3001
noncomputable def c516tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fcff8ffefff8c3ef3f40f2c3c83fe
noncomputable def c516t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c516tl c516tr
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c516t⟩
theorem c516tl_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tl.values = true := by
  decide +kernel
theorem c516tr_closed : every (GhostNGram.checkLocal c516M c516S 1) c516tr.values = true := by
  decide +kernel
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c516tl c516tr (by decide +kernel) c516tl_closed c516tr_closed
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 16677425097
noncomputable def c517t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3ffbffe30fbc3203c83fe33f40c100f4cfc00c3c30f3f3cfd
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c517t⟩
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  decide +kernel
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 20517425097
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0f230f83fe030403d00c3c3033f0cfd
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 21797425097
noncomputable def c519t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fc0f230f83fe030403d00c3c3033f0cfd
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  decide +kernel
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 7717425197
noncomputable def c520tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc1ffc0cfc3ff3f3000c3c300cc3cf0
noncomputable def c520tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cf3e0ff80f20cf4cfd3ff4c3e
noncomputable def c520t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c520tl c520tr
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c520t⟩
theorem c520tl_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tl.values = true := by
  decide +kernel
theorem c520tr_closed : every (GhostNGram.checkLocal c520M c520S 1) c520tr.values = true := by
  decide +kernel
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c520tl c520tr (by decide +kernel) c520tl_closed c520tr_closed
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 431024937
noncomputable def c521t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0f230f80c100c000c303003d
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  decide +kernel
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 431024957
noncomputable def c522t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0303c8c3e0304030303003d
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  decide +kernel
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 3311024817
noncomputable def c523tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf233f7cfd03c803d00c3c30030703d
noncomputable def c523tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333cffe30fbc3e0ffbffe
noncomputable def c523t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c523tl c523tr
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c523t⟩
theorem c523tl_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tl.values = true := by
  decide +kernel
theorem c523tr_closed : every (GhostNGram.checkLocal c523M c523S 1) c523tr.values = true := by
  decide +kernel
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c523tl c523tr (by decide +kernel) c523tl_closed c523tr_closed
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 4591024817
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f233f7cfd03cb0c100c3c30030403d
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cfc33333cffe30f83fecffbffe
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12350) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12350) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 5871024817
noncomputable def c525tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff20fcb3f203c8cfdf3f70f203f70c100f7c3000c0c3003070fd
noncomputable def c525tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfc03f033f0cfc0ffffb3fe3ffbcfe30f8cfe0ff8033
noncomputable def c525t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c525tl c525tr
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c525t⟩
theorem c525tl_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tl.values = true := by
  decide +kernel
theorem c525tr_closed : every (GhostNGram.checkLocal c525M c525S 1) c525tr.values = true := by
  decide +kernel
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c525tl c525tr (by decide +kernel) c525tl_closed c525tr_closed
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 9711024817
noncomputable def c526tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcfc3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c526tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cff4f0fd3f3f4333d00304003d030f43f3d
noncomputable def c526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c526tll c526tlr
noncomputable def c526tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff3cfccf3cf3c3f0f3fccc330f3c33cfc330fff8f033033f800f20c0f83c3e0cff8f333
noncomputable def c526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c526tl c526tr
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c526t⟩
theorem c526tll_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tll.values = true := by
  decide +kernel
theorem c526tlr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tlr.values = true := by
  decide +kernel
theorem c526tl_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c526tll c526tlr (by decide +kernel) c526tll_closed c526tlr_closed
theorem c526tr_closed : every (GhostNGram.checkLocal c526M c526S 2) c526tr.values = true := by
  decide +kernel
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 2) c526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c526tl c526tr (by decide +kernel) c526tl_closed c526tr_closed
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 12271024817
noncomputable def c527tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f0fffc3ff30fc3c3fcf00f0c3fc30000c03030fc0c3f330
noncomputable def c527tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303e0f0f8fffd003c803f23c3f4fcfd000f40c3d003f4f3fd
noncomputable def c527tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c527tll c527tlr
noncomputable def c527trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f3c03cf3333fccc000f000ccf0330f3f833fe0fff8fc33
noncomputable def c527trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3cf0cf3f33cf3cf3cc3c3f0f0f03cfc0f0cc3cff0f
noncomputable def c527tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3087) c527trl c527trr
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12542) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c527t⟩
theorem c527tll_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tll.values = true := by
  decide +kernel
theorem c527tlr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tlr.values = true := by
  decide +kernel
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c527tll c527tlr (by decide +kernel) c527tll_closed c527tlr_closed
theorem c527trl_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trl.values = true := by
  decide +kernel
theorem c527trr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527trr.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 2) c527tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3087) c527trl c527trr (by decide +kernel) c527trl_closed c527trr_closed
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 2) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12542) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 16111024817
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f40f200f7c3d33f7c01030400100c3c30c0070c1
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffef0cfc3f0ffb3fe30f8cfef3f8ffe
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 17391024817
noncomputable def c529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0cccff3ffbc3e0ffbffe03c8cfdf3f40c100c3c3000f4c3e
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c529t⟩
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  decide +kernel
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 18671024817
noncomputable def c530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfffff83fe3ffbc3303c8cfdf3f40c100c3c3000f4c3e
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c530t⟩
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  decide +kernel
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 22511024817
noncomputable def c531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf20fc83fd3ff7ffd00f4cfd00c3c300307cfd
noncomputable def c531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc3333f83fe3ffbc3f
noncomputable def c531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c531tl c531tr
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c531t⟩
theorem c531tl_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tl.values = true := by
  decide +kernel
theorem c531tr_closed : every (GhostNGram.checkLocal c531M c531S 1) c531tr.values = true := by
  decide +kernel
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c531tl c531tr (by decide +kernel) c531tl_closed c531tr_closed
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 23791024817
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc3303c8cfdf3f40c100c3c3000f4c3e
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 1071024937
noncomputable def c533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cfff3f0ccc3e3cfbf330cf40c100f4ccc00c030c3f300f2
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c533t⟩
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 1) c533t.values = true := by
  decide +kernel
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 1071024957
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efccc03d0cf4fcc00c0ccc03040f2
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 245424997
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30303c8c3e0304030033003d
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 5887024817
noncomputable def c536t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf0f3c03330f8cfe003c0fd03c80c100c0c3000f43f2
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c536t⟩
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 1) c536t.values = true := by
  decide +kernel
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 10687024817
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333c0c3033cf3ef0f833efcf8cf20cc80f200f40300cc00c10cf4c3e
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 11327024817
noncomputable def c538tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f23fc80f20ff433233c803d0cf40c100c03f00f040fd
noncomputable def c538tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3f3c0cffff80f3333ccfef3f8f3ef0f833efcf8ffe
noncomputable def c538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c538tl c538tr
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c538t⟩
theorem c538tl_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tl.values = true := by
  decide +kernel
theorem c538tr_closed : every (GhostNGram.checkLocal c538M c538S 1) c538tr.values = true := by
  decide +kernel
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c538tl c538tr (by decide +kernel) c538tl_closed c538tr_closed
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 18687024817
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff8f0330c0f833fe3cff8f0fdfc3f400c1000c3f030000f400f2
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffff0ff0cffc00ff0c0fff03f3c3fcf3ff
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 2) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 2) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 4226384897
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc304cc1f30700c00c303000300c1
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f000cc03303ccf2c0c80f2c3cbcf2
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 4226384957
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300cc0f03c803dc0cb0f20307001300700c00c000c00070c1
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 4226384997
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330030c03c00f20000c300300304003d000c0000c30030c032
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 2) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 4226385157
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4cc1f3040c100c003cc0f30c1
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc03303ccf2c0c80f2c3cbcf2
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 4226385177
noncomputable def c544t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff3cb0f233c8c03c0cb0c100f703c00c003c03040f2
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c544t⟩
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  decide +kernel
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 4226385197
noncomputable def c545tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c8c0f2000f4033d300c8c33c00304c03c000c0033000cf00cc1
noncomputable def c545tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330fccc3f3cc30c03f300fcc30c0cc3333cb30030c30c3cc3
noncomputable def c545t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c545tl c545tr
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c545t⟩
theorem c545tl_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tl.values = true := by
  decide +kernel
theorem c545tr_closed : every (GhostNGram.checkLocal c545M c545S 2) c545tr.values = true := by
  decide +kernel
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 2) c545t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c545tl c545tr (by decide +kernel) c545tl_closed c545tr_closed
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 4290384817
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2300f03dc0cb0c100c00c100f40f2
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 4373584817
noncomputable def c547t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c30cf00fc8c00ecc00c00fd300c800c1000c03030000f400f2
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c547t⟩
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  decide +kernel
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 4389584817
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cb0fdc0c80f2c30403d00c0c3003040fd
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300cc0f333c03ecfc8ff2ffcb03e
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 4405584817
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc032000f403fd03ff43ff0000c030f00cfc000c1
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcfcc00c300f0cf3cc3fe03fc8c03e303f8cffe
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 2) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 2) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 4552784817
noncomputable def c550tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303200f40fd33f40c100c3c3000070c1
noncomputable def c550tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfcf38c33303f00ec3c83f2cfc83ce
noncomputable def c550t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c550tl c550tr
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c550t⟩
theorem c550tl_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tl.values = true := by
  decide +kernel
theorem c550tr_closed : every (GhostNGram.checkLocal c550M c550S 1) c550tr.values = true := by
  decide +kernel
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c550tl c550tr (by decide +kernel) c550tl_closed c550tr_closed
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 4555984817
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f3ce30cc0cec3c800e0f3b03233f4032c304030f0c00c100f40f2
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 4559184817
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33f2c3c83f2c0c8cfdf3f40f203f70c100f7c3000c0c3003070fd
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf033cc33303f0cfff3b3ce3f3b00effc800e0f38033
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 4565584817
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5e999bd03e00000e08000519999d00080001634000319999d7c0e000ee94003de8ccc0001e3bd3300003b18ccc0000000006020748000180000f46333000000003201
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf466613c003de9984f7c0e000120c007800082f000ec66613c078518c66601e17a319980f80077a1e00014ccce08000000b79201e0c6319980780ef4666
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 53687170) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2f4cd199633201dc77a5e8ca318c6300018000), (unpackWindows 5 3 5 0x1f0001ef81c0038000), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 2) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 2) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 53687170) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 4568784817
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf40fd0f040c1c3073c1cc04c010c0400100c3c30c004f01
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf30cc3cecf38c0fc0383f2cfc80f20ff7032c3cb0ce
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 4575184817
noncomputable def c555tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40c1c30403df3c0ff000c3c3033c3ff0
noncomputable def c555tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcb0f20fcb3f2fff70320ff73fd3ff40f2
noncomputable def c555tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c555tll c555tlr
noncomputable def c555trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccc33f0cc333cf38fcec03b0ce0f3bfce
noncomputable def c555trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfcc3cf0ffcccc0f0c3ff0f
noncomputable def c555tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c555trl c555trr
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c555t⟩
theorem c555tll_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tll.values = true := by
  decide +kernel
theorem c555tlr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tlr.values = true := by
  decide +kernel
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c555tll c555tlr (by decide +kernel) c555tll_closed c555tlr_closed
theorem c555trl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555trl.values = true := by
  decide +kernel
theorem c555trr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555trr.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c555trl c555trr (by decide +kernel) c555trl_closed c555trr_closed
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 4584784817
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33303c3fe03cb0f2cff803d33f40c100c3c30c307032
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 4587984817
noncomputable def c557tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbcfdc0cbc32c30403d00c3c300304cfd
noncomputable def c557tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303fffe30cfc330ffb3fef0f8cfef3f8ffe
noncomputable def c557t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c557tl c557tr
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c557t⟩
theorem c557tl_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tl.values = true := by
  decide +kernel
theorem c557tr_closed : every (GhostNGram.checkLocal c557M c557S 1) c557tr.values = true := by
  decide +kernel
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c557tl c557tr (by decide +kernel) c557tl_closed c557tr_closed
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 4591184817
noncomputable def c558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccf30ccc0f0ffb0f2c0fb3fec0c803d33f40c100c3c30c3040f2
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c558t⟩
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  decide +kernel
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 4597584817
noncomputable def c559tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff003fc03ff0cffc333f0000c0f0300cfc0f3f0
noncomputable def c559tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ffd03ff4cffd0fff730fd03f04003d0c3f403fd
noncomputable def c559tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c559tll c559tlr
noncomputable def c559trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3fef03f803fe30ffb3ff2003c80ff20ffc8c0fe
noncomputable def c559trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff3cf3cf0ff3c300f33ffbcffecc0cc33cf
noncomputable def c559tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4094) c559trl c559trr
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 5 3 2 0xfcc3300), c559t⟩
theorem c559tll_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tll.values = true := by
  decide +kernel
theorem c559tlr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tlr.values = true := by
  decide +kernel
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c559tll c559tlr (by decide +kernel) c559tll_closed c559tlr_closed
theorem c559trl_closed : every (GhostNGram.checkLocal c559M c559S 2) c559trl.values = true := by
  decide +kernel
theorem c559trr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559trr.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 2) c559tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4094) c559trl c559trr (by decide +kernel) c559trl_closed c559trr_closed
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 2) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 4600784817
noncomputable def c560tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff043c1cf04fc1c304cc100c3c300307cc1
noncomputable def c560tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cb3fd3ff7ffd33f7cfdc0f40fdc3f43fd
noncomputable def c560tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c560tll c560tlr
noncomputable def c560trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffbff2c0fb0fe0fcb3f2c3c8cf2f3c8ff2
noncomputable def c560trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3cc0f3ffbffe30cfc0f
noncomputable def c560tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c560trl c560trr
noncomputable def c560t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c560tl c560tr
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c560t⟩
theorem c560tll_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tll.values = true := by
  decide +kernel
theorem c560tlr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tlr.values = true := by
  decide +kernel
theorem c560tl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c560tll c560tlr (by decide +kernel) c560tll_closed c560tlr_closed
theorem c560trl_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trl.values = true := by
  decide +kernel
theorem c560trr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560trr.values = true := by
  decide +kernel
theorem c560tr_closed : every (GhostNGram.checkLocal c560M c560S 1) c560tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c560trl c560trr (by decide +kernel) c560trl_closed c560trr_closed
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c560tl c560tr (by decide +kernel) c560tl_closed c560tr_closed
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 4603984817
noncomputable def c561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcb3f233c80f2c3cbcf2f3f403d33f40c100c3c30c307032
noncomputable def c561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333cc0ff03fccffffb3fe3ffb0feffcb03e0ff8c33
noncomputable def c561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c561tl c561tr
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c561t⟩
theorem c561tl_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tl.values = true := by
  decide +kernel
theorem c561tr_closed : every (GhostNGram.checkLocal c561M c561S 1) c561tr.values = true := by
  decide +kernel
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c561tl c561tr (by decide +kernel) c561tl_closed c561tr_closed
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 4866384957
noncomputable def c562t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ccc0f03c803dc0cb0f203073013c070cc00c00cc0c070c1
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c562t⟩
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  decide +kernel
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 4933584817
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c3f703203c803d00c00c1c3040fd
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333f00ecfc8ff2ffc8c33
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 4949584817
noncomputable def c564tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33003cc0fc300ccc333303c0c03c30000c03030cc0c33c30
noncomputable def c564tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303f4033d03cf400fd03304003dcfcc0ff30003040c3d
noncomputable def c564tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c564tlll c564tllr
noncomputable def c564tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc8cffd300c8cc320f3f73cfdcc3f40cfd333f4c3fd
noncomputable def c564tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc833f2ccfc8cff2333c803f2003c8c0f2033c8c3f2
noncomputable def c564tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53042) c564tlrl c564tlrr
noncomputable def c564tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c564tll c564tlr
noncomputable def c564trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0338cf0ef3c38c0cef3038c30e3003bc00e3303bc30e
noncomputable def c564trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfccf3033cf0cf3333f0f38cfcef333803ce30f3bcfce
noncomputable def c564trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52430) c564trll c564trlr
noncomputable def c564trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f3c0f0cc3f330f0c03f300fcf3cf33f3cffcc3c0f
noncomputable def c564trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3f33cf3cf3f3fcf0f33f3ccf0c33f30cf3c33cfccf
noncomputable def c564trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212751) c564trrl c564trrr
noncomputable def c564tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c564trl c564trr
noncomputable def c564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c564tl c564tr
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3300), c564t⟩
theorem c564tlll_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlll.values = true := by
  decide +kernel
theorem c564tllr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tllr.values = true := by
  decide +kernel
theorem c564tll_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c564tlll c564tllr (by decide +kernel) c564tlll_closed c564tllr_closed
theorem c564tlrl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlrl.values = true := by
  decide +kernel
theorem c564tlrr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlrr.values = true := by
  decide +kernel
theorem c564tlr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53042) c564tlrl c564tlrr (by decide +kernel) c564tlrl_closed c564tlrr_closed
theorem c564tl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c564tll c564tlr (by decide +kernel) c564tll_closed c564tlr_closed
theorem c564trll_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trll.values = true := by
  decide +kernel
theorem c564trlr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trlr.values = true := by
  decide +kernel
theorem c564trl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52430) c564trll c564trlr (by decide +kernel) c564trll_closed c564trlr_closed
theorem c564trrl_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trrl.values = true := by
  decide +kernel
theorem c564trrr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trrr.values = true := by
  decide +kernel
theorem c564trr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212751) c564trrl c564trrr (by decide +kernel) c564trrl_closed c564trrr_closed
theorem c564tr_closed : every (GhostNGram.checkLocal c564M c564S 2) c564tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c564trl c564trr (by decide +kernel) c564trl_closed c564trr_closed
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 2) c564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c564tl c564tr (by decide +kernel) c564tl_closed c564tr_closed
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 4965584817
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf203f70fdc0cb0c100c0c30030403d
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30ccc0f333fff20fcb3f23fcb03e
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 4981584817
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd300c803fd000f4c0fd0cff43ff00030433f0000c0f0f003fc00fc1
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c3fcfcc0cc300f3c33cc3fe03ffbc03e0cfc80ff2303f8cffe
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 2) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 2) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 5013584817
noncomputable def c567tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfd00304003d030f43330000c030300f0c03f30
noncomputable def c567tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3303803f230038cf32300c8cc3230cc800f2
noncomputable def c567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c567tll c567tlr
noncomputable def c567trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccf3033cf0ccc3ce33c38c0ce33338cfce
noncomputable def c567trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33c3c0f0c33f3ff3cc3cf3cf3ccfcc300f
noncomputable def c567tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c567trl c567trr
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49934) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c567t⟩
theorem c567tll_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tll.values = true := by
  decide +kernel
theorem c567tlr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tlr.values = true := by
  decide +kernel
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c567tll c567tlr (by decide +kernel) c567tll_closed c567tlr_closed
theorem c567trl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567trl.values = true := by
  decide +kernel
theorem c567trr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567trr.values = true := by
  decide +kernel
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c567trl c567trr (by decide +kernel) c567trl_closed c567trr_closed
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 2) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49934) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 5045584817
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c300f0cf3ccffe303f8c3fecc0cc00f203ff4c0320030400300cfc03ff0000f40ff2
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 2) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 5077584817
noncomputable def c569tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032f30403dc0f70c100c30300304cc1
noncomputable def c569tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf303fc0f033c00ec3c8cf2f3c8c33
noncomputable def c569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c569tl c569tr
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c569t⟩
theorem c569tl_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tl.values = true := by
  decide +kernel
theorem c569tr_closed : every (GhostNGram.checkLocal c569M c569S 1) c569tr.values = true := by
  decide +kernel
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c569tl c569tr (by decide +kernel) c569tl_closed c569tr_closed
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 5093584817
noncomputable def c570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f20fcb0fdc0c80f2c30403d00c0c3003040fd
noncomputable def c570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccfc0f8c333fcbff200f8c0f
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c570t⟩
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tl.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 1) c570tr.values = true := by
  decide +kernel
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 5109584817
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0320cff40ffd303f40fc1000f403fd003040ff00ffc0f0f0000c0c0f00cfc033c1
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf3c3fcf3033f30330c03cf0cf03ff8c0fe30ffb003e0cfc80ff2f00f8cffe
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 2) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 2) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 5525584817
noncomputable def c572tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3043f303fcc000c13c0c00f30000c0c0300c0c0cf30
noncomputable def c572tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfd003f430fd033f40f3d0f304003d300f4cf3d
noncomputable def c572tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3265) c572tll c572tlr
noncomputable def c572trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x303c3c000cc003f000c03f20c3c80cf20f3c803ce
noncomputable def c572trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ccf0fc3cff0f0c33cf00ff0f0cc00f0c03ccf0f
noncomputable def c572tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50115) c572trl c572trr
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0x3c3300), c572t⟩
theorem c572tll_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tll.values = true := by
  decide +kernel
theorem c572tlr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tlr.values = true := by
  decide +kernel
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3265) c572tll c572tlr (by decide +kernel) c572tll_closed c572tlr_closed
theorem c572trl_closed : every (GhostNGram.checkLocal c572M c572S 2) c572trl.values = true := by
  decide +kernel
theorem c572trr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572trr.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 2) c572tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50115) c572trl c572trr (by decide +kernel) c572trl_closed c572trr_closed
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 2) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 5535184817
noncomputable def c573tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc1330c03c303f0c0f030000c0c0300c0c00c30
noncomputable def c573tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c830fd003c8cc3d000f4c03d030f400fd
noncomputable def c573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12481) c573tll c573tlr
noncomputable def c573trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30f033300fcc0303c0fc00300f3b00033000f0c03
noncomputable def c573trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33c3c0f3f03cf00ff3c0cc00f0c03ccc0f
noncomputable def c573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52995) c573trl c573trr
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 4 3 2 0x3c3300), c573t⟩
theorem c573tll_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tll.values = true := by
  decide +kernel
theorem c573tlr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tlr.values = true := by
  decide +kernel
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12481) c573tll c573tlr (by decide +kernel) c573tll_closed c573tlr_closed
theorem c573trl_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trl.values = true := by
  decide +kernel
theorem c573trr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573trr.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 2) c573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52995) c573trl c573trr (by decide +kernel) c573trl_closed c573trr_closed
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 2) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 5557584817
noncomputable def c574tllll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19680018db067e1b9d76c21f86e75db001e000636c19686e75db0000000006000006e7518001e1b9d76c21686e75db0
noncomputable def c574tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21f7ee75dc0659fb9d7702167ee75dc067dfb9d7700007ee75dc067e000636c21f80018db0001e0023700077ee75dc0
noncomputable def c574tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2295660121520) c574tllll c574tlllr
noncomputable def c574tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11b9bd00013a8c804002000058d0009b9d56361f78018dc0659e00637021678018dc067de00637000000003201
noncomputable def c574tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20cf831b9bd000e0c6e6f60cb031b9bd7c2c0c6e6f60cfcebb9bd000f3aee6f60cb4ebb9bd7c2d3aee6f5f0fcebb9bd
noncomputable def c574tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82557373) c574tllrl c574tllrr
noncomputable def c574tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32078138816) c574tlll c574tllr
noncomputable def c574tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x20cf831be41000e0c6f9060cb031be417c2c0c6f9060cfcebbe41000f3aef9060cb4ebbe417c2d3aef905f0fcebbe41
noncomputable def c574tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19fe00185ed01f800617b596e00185ed85b800617b59fe6e755ed01f9b9d57b596e6e755ed85b9b9d57b61fe6e755ed
noncomputable def c574tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2134467788353) c574tlrll c574tlrlr
noncomputable def c574tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3f065773fda00018dcea78f065773fdab4195dcff680004eab79200008dcce0800057733820000002de480005773a9e
noncomputable def c574tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3be18dcff6bf066373fda03e18dcff68f066373fda3be15dcff6acf85773fdafbe15dcff6ad066373fda
noncomputable def c574tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66663694298) c574tlrrl c574tlrrr
noncomputable def c574tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2335925437933) c574tlrl c574tlrr
noncomputable def c574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2134467787197) c574tll c574tlr
noncomputable def c574trlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f0b030b7f27c3f3aadfc8003830b7f2832c0c2dfc9f0b4eab7f2fbe18dcff68003ceab7f2832d3aadfca0cfceab7f2
noncomputable def c574trllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf066373afe3be15dcebfacf85773afefbe15dcebfbf065773afe7c3e0c2dfc8f065773afeb4195dcebf80f85773afe
noncomputable def c574trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2254726805490) c574trlll c574trllr
noncomputable def c574trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7ee7582f03e0000100cf060000c23001e00020becf86373afefc198dcebf80f86373afe3be18dcebfbef86373afe
noncomputable def c574trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21f7801882f659e00620be167801882f67de00620be1f7ee7582f659fb9d60be167ee7582f67dfb9d60bc077801882f
noncomputable def c574trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32193861679) c574trlrl c574trlrr
noncomputable def c574trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3094091348734) c574trll c574trlr
noncomputable def c574trrll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f0f831b84f832c0c6e13df0b031b84f833e0c6e13e0cfcebb84f000f3aee13e0cb4ebb84f7c2d3aee13df0fcebb84f
noncomputable def c574trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3f066373b57fbe15dced5cf066373b57b4198dced5cef85773b57b4195dced5ff065773b5703e15dced5ecf85773b57
noncomputable def c574trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1032494463831) c574trrll c574trrlr
noncomputable def c574trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78000866f3be0000318ecf80000c63fbe0000318ed060000c633be18dced5ecf86373b57fbe18dced5ff060000c63
noncomputable def c574trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x87e000619be168001866f67e000619be1f86e7566f65a1b9d59be1686e7566f67e1b9d59bd968001866f
noncomputable def c574trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32328078959) c574trrrl c574trrrr
noncomputable def c574trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 66676276055) c574trrl c574trrr
noncomputable def c574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940685391) c574trl c574trr
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3090333253594) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x31b9d76046c00c6e75c6e75dcc0040000), (unpackWindows 24 3 5 0x7c3f067df0b419687e0cfc216832d0fbe167c0ef801f001e10fbd9f7c2cf659e03bc007fe0cb41878300038000), c574t⟩
theorem c574tllll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tllll.values = true := by
  decide +kernel
theorem c574tlllr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlllr.values = true := by
  decide +kernel
theorem c574tlll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2295660121520) c574tllll c574tlllr (by decide +kernel) c574tllll_closed c574tlllr_closed
theorem c574tllrl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tllrl.values = true := by
  decide +kernel
theorem c574tllrr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tllrr.values = true := by
  decide +kernel
theorem c574tllr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82557373) c574tllrl c574tllrr (by decide +kernel) c574tllrl_closed c574tllrr_closed
theorem c574tll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32078138816) c574tlll c574tllr (by decide +kernel) c574tlll_closed c574tllr_closed
theorem c574tlrll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlrll.values = true := by
  decide +kernel
theorem c574tlrlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlrlr.values = true := by
  decide +kernel
theorem c574tlrl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2134467788353) c574tlrll c574tlrlr (by decide +kernel) c574tlrll_closed c574tlrlr_closed
theorem c574tlrrl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlrrl.values = true := by
  decide +kernel
theorem c574tlrrr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlrrr.values = true := by
  decide +kernel
theorem c574tlrr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66663694298) c574tlrrl c574tlrrr (by decide +kernel) c574tlrrl_closed c574tlrrr_closed
theorem c574tlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2335925437933) c574tlrl c574tlrr (by decide +kernel) c574tlrl_closed c574tlrr_closed
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2134467787197) c574tll c574tlr (by decide +kernel) c574tll_closed c574tlr_closed
theorem c574trlll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trlll.values = true := by
  decide +kernel
theorem c574trllr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trllr.values = true := by
  decide +kernel
theorem c574trll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2254726805490) c574trlll c574trllr (by decide +kernel) c574trlll_closed c574trllr_closed
theorem c574trlrl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trlrl.values = true := by
  decide +kernel
theorem c574trlrr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trlrr.values = true := by
  decide +kernel
theorem c574trlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32193861679) c574trlrl c574trlrr (by decide +kernel) c574trlrl_closed c574trlrr_closed
theorem c574trl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3094091348734) c574trll c574trlr (by decide +kernel) c574trll_closed c574trlr_closed
theorem c574trrll_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trrll.values = true := by
  decide +kernel
theorem c574trrlr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trrlr.values = true := by
  decide +kernel
theorem c574trrl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1032494463831) c574trrll c574trrlr (by decide +kernel) c574trrll_closed c574trrlr_closed
theorem c574trrrl_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trrrl.values = true := by
  decide +kernel
theorem c574trrrr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trrrr.values = true := by
  decide +kernel
theorem c574trrr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32328078959) c574trrrl c574trrrr (by decide +kernel) c574trrrl_closed c574trrrr_closed
theorem c574trr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 66676276055) c574trrl c574trrr (by decide +kernel) c574trrl_closed c574trrr_closed
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 2) c574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940685391) c574trl c574trr (by decide +kernel) c574trl_closed c574trr_closed
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 2) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3090333253594) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 5567184817
noncomputable def c575tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30c1033043f303fcc000c13c0c00f30000c0c0300c0c0cf30
noncomputable def c575tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3c80cfd0f3f400f233cf400fd000f4c03d03cf430fd
noncomputable def c575tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15553) c575tll c575tlr
noncomputable def c575trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0f03c330f0fc3c3c000cc0030f3c803f200ffbc003
noncomputable def c575trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33c3f0f3fc3c30cf0c03cf00f33f0fcfc33003ccf0f
noncomputable def c575tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200643) c575trl c575trr
noncomputable def c575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c575tl c575tr
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0x3c3300), c575t⟩
theorem c575tll_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tll.values = true := by
  decide +kernel
theorem c575tlr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tlr.values = true := by
  decide +kernel
theorem c575tl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15553) c575tll c575tlr (by decide +kernel) c575tll_closed c575tlr_closed
theorem c575trl_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trl.values = true := by
  decide +kernel
theorem c575trr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575trr.values = true := by
  decide +kernel
theorem c575tr_closed : every (GhostNGram.checkLocal c575M c575S 2) c575tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200643) c575trl c575trr (by decide +kernel) c575trl_closed c575trr_closed
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 2) c575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c575tl c575tr (by decide +kernel) c575tl_closed c575tr_closed
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 5826384817
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f203f70fd03cb0c100c0c30030403d
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333c033cfc8ff2ffcb033
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 6146384817
noncomputable def c577tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333c1f0f0433c1c0f0700c100f04c3c1cc3c3c0f00c3c300f0000c000f0303c000c1
noncomputable def c577tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcb03f2003c8c3fdf0ff700f200ff4c0fdf03f400fdfcf04003dc03f703fd
noncomputable def c577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c577tll c577tlr
noncomputable def c577trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30033fffc80033cffcbcff20ffc8fff2c3fcbf3f203fcb33f2f0fc833f23cfc8cff2
noncomputable def c577trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cf0cf3cf0cffc33f33cf0c33cc0cff033fc00fc003cc00f0c03f30cf
noncomputable def c577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c577trl c577trr
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c577t⟩
theorem c577tll_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tll.values = true := by
  decide +kernel
theorem c577tlr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tlr.values = true := by
  decide +kernel
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c577tll c577tlr (by decide +kernel) c577tll_closed c577tlr_closed
theorem c577trl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577trl.values = true := by
  decide +kernel
theorem c577trr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577trr.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c577trl c577trr (by decide +kernel) c577trl_closed c577trr_closed
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 2) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 8386384897
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf40fd3c300c1c304c0c0c3000c00c0c30c03330c
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf03cf0f3303cff200cc3f203cb0f2cfcb033
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 8258385077
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0f2f00c03d00c003c0304c32
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 8898385077
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d3cf3f3c0307c3c00c003c30f033c
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333fcf2f0c80f233cbc33
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 10955984817
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc0f00380ce0f38cfd00c80c100c3c3000f40f2
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 10987984817
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f3f4c32f0c803d00c3c300304cfd
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303fffef0cc3fef0f8cfef3f8ffe
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 14085584877
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f200383ce030403d00c3c300330cfd
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 14085585077
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f4cfd3307cc100f70fc0307c3000c303003f30c1
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ff3ce3f3bfcef3c8c0e03cb0f233c83ce
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 14085585097
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f33f40f20f380c100c3c3003f003d
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 14155984817
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3203c8cfd00f703df3f70c13307c3000c30300307cc1
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f3f3bfce300f0ce0f3800e33cbcf2033b3ce
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 14219984817
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f70c100f700100c3c3000040c1
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff3ce300c0ce03cb0f200383ce
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 14283984817
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30ff3ce300c0cec3c800e0f3b03233f4032c304030f0c00c100f40f2
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 14347984817
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c8cfd00cb0c100c3c30030403d
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30ff003300f3ce00380ce0f38003
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 14539984817
noncomputable def c590t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc3f00380ce0f38cfd00c80c100c3c3000f40f2
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c590t⟩
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  decide +kernel
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 14603984817
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cc3f00380ce0f38cfd00c80c100c3c3000f40f2
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part108
