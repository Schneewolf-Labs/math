import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part180
noncomputable def c494M : Machine 4 := unpackMachine4 2617077337
noncomputable def c494tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd003c4c0f1003f4c0cc000c03330cccc0c031
noncomputable def c494tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccc3f300f0cc3f303e333f730320c0f8300f
noncomputable def c494t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c494tl c494tr
noncomputable def c494S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c494t⟩
theorem c494tl_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tl.values = true := by
  decide +kernel
theorem c494tr_closed : every (GhostNGram.checkLocal c494M c494S 2) c494tr.values = true := by
  decide +kernel
theorem c494t_closed : every (GhostNGram.checkLocal c494M c494S 2) c494t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c494tl c494tr (by decide +kernel) c494tl_closed c494tr_closed
noncomputable def c494 : VerifiedNonhalting4 := ⟨c494M,
  GhostNGram.check_neverHalts c494M c494S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c494t_closed)⟩
noncomputable def c495M : Machine 4 := unpackMachine4 2617077537
noncomputable def c495t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf3f300f0cf3c303e33ff730320c03cc0fd003c400fd303f000300cfc333f0300c40ffd
noncomputable def c495S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c495t⟩
theorem c495t_closed : every (GhostNGram.checkLocal c495M c495S 2) c495t.values = true := by
  decide +kernel
noncomputable def c495 : VerifiedNonhalting4 := ⟨c495M,
  GhostNGram.check_neverHalts c495M c495S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c495t_closed)⟩
noncomputable def c496M : Machine 4 := unpackMachine4 2681397217
noncomputable def c496tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f70fd33f703d3fc7ff103f43f133c7cf103c4030c0c3031c3c73f1
noncomputable def c496tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccf300ccfef3f8c0f03f8c3ef0fbffdcff4ffd30cb0fe
noncomputable def c496t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c496tl c496tr
noncomputable def c496S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c496t⟩
theorem c496tl_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tl.values = true := by
  decide +kernel
theorem c496tr_closed : every (GhostNGram.checkLocal c496M c496S 1) c496tr.values = true := by
  decide +kernel
theorem c496t_closed : every (GhostNGram.checkLocal c496M c496S 1) c496t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c496tl c496tr (by decide +kernel) c496tl_closed c496tr_closed
noncomputable def c496 : VerifiedNonhalting4 := ⟨c496M,
  GhostNGram.check_neverHalts c496M c496S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c496t_closed)⟩
noncomputable def c497M : Machine 4 := unpackMachine4 3321397217
noncomputable def c497tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd03f7ff1c0f70fdcfc70f10fc703100c3c3003c4ff1
noncomputable def c497tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303fcfe30cfc0fc3f8c3e03fbffdcff4ffd30c8cfe
noncomputable def c497t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c497tl c497tr
noncomputable def c497S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c497t⟩
theorem c497tl_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tl.values = true := by
  decide +kernel
theorem c497tr_closed : every (GhostNGram.checkLocal c497M c497S 1) c497tr.values = true := by
  decide +kernel
theorem c497t_closed : every (GhostNGram.checkLocal c497M c497S 1) c497t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c497tl c497tr (by decide +kernel) c497tl_closed c497tr_closed
noncomputable def c497 : VerifiedNonhalting4 := ⟨c497M,
  GhostNGram.check_neverHalts c497M c497S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c497t_closed)⟩
noncomputable def c498M : Machine 4 := unpackMachine4 15415477397
noncomputable def c498t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3ff008c3e00ffc3103c7c0c00c0c0c30c40fd
noncomputable def c498S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c498t⟩
theorem c498t_closed : every (GhostNGram.checkLocal c498M c498S 1) c498t.values = true := by
  decide +kernel
noncomputable def c498 : VerifiedNonhalting4 := ⟨c498M,
  GhostNGram.check_neverHalts c498M c498S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c498t_closed)⟩
noncomputable def c499M : Machine 4 := unpackMachine4 15417077337
noncomputable def c499tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff31003c4fc313ff30f0313ccc4f0cc3f330330c000c00c0c0fc30f3cc
noncomputable def c499tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0fc3c3ffffc8303e0f0fbf0f2ff3cbf332fc0cbfc32ffccbf3f2
noncomputable def c499t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c499tl c499tr
noncomputable def c499S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c499t⟩
theorem c499tl_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tl.values = true := by
  decide +kernel
theorem c499tr_closed : every (GhostNGram.checkLocal c499M c499S 2) c499tr.values = true := by
  decide +kernel
theorem c499t_closed : every (GhostNGram.checkLocal c499M c499S 2) c499t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c499tl c499tr (by decide +kernel) c499tl_closed c499tr_closed
noncomputable def c499 : VerifiedNonhalting4 := ⟨c499M,
  GhostNGram.check_neverHalts c499M c499S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c499t_closed)⟩
noncomputable def c500M : Machine 4 := unpackMachine4 15417077377
noncomputable def c500tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfd0f3f4f0fdfc3c400fdfc3f7f031003c7f0cc000c0f0cc3c0c4f0f1
noncomputable def c500tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ccfff33f0c0fff03f0ccfc333e3ccf8303eff3f7f032fc0fbf33e
noncomputable def c500t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c500tl c500tr
noncomputable def c500S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c500t⟩
theorem c500tl_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tl.values = true := by
  decide +kernel
theorem c500tr_closed : every (GhostNGram.checkLocal c500M c500S 2) c500tr.values = true := by
  decide +kernel
theorem c500t_closed : every (GhostNGram.checkLocal c500M c500S 2) c500t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c500tl c500tr (by decide +kernel) c500tl_closed c500tr_closed
noncomputable def c500 : VerifiedNonhalting4 := ⟨c500M,
  GhostNGram.check_neverHalts c500M c500S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c500t_closed)⟩
noncomputable def c501M : Machine 4 := unpackMachine4 15417077397
noncomputable def c501tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33c7cf103f7c3100c0cccf3300f1
noncomputable def c501tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff0c8c3ef0fbc3f
noncomputable def c501t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c501tl c501tr
noncomputable def c501S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c501t⟩
theorem c501tl_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tl.values = true := by
  decide +kernel
theorem c501tr_closed : every (GhostNGram.checkLocal c501M c501S 1) c501tr.values = true := by
  decide +kernel
theorem c501t_closed : every (GhostNGram.checkLocal c501M c501S 1) c501t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c501tl c501tr (by decide +kernel) c501tl_closed c501tr_closed
noncomputable def c501 : VerifiedNonhalting4 := ⟨c501M,
  GhostNGram.check_neverHalts c501M c501S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c501t_closed)⟩
noncomputable def c502M : Machine 4 := unpackMachine4 15417077537
noncomputable def c502tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b56fccf2d2375bf33cb46adb99e66b2eb6e6799ac046f99e66b011b80077946ada77e66b00004f33180000000006000003f331806aea001de52eb69df99ac
noncomputable def c502tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x666328100000026255aba8000281046e0000a0400000032815b5603bf35000880efcdc8dd73ccf2d00001df99c4000199e6710008cf33cdc
noncomputable def c502tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569222507700) c502tll c502tlr
noncomputable def c502trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x23728000382000a000123aeb6e6795cd046f99e57357528000382bada77e573411b9df95cd6ada001d6f6eb680075bd6ada77e5735ab6e6795cd
noncomputable def c502trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16d5cf336e78dd73ccdb9e37580ef6e75b56fccdb9e375bf336e70022fccee9c008cf33ba7000b3ccd2396d58000a9f00220002e9d6d580ef6e7
noncomputable def c502tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 737358990) c502trl c502trr
noncomputable def c502t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107387029) c502tl c502tr
noncomputable def c502S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x199e4efccf337e6603bc0038000), (unpackWindows 8 3 5 0x46ed5d4008dd6d6adb1bad6d58000), c502t⟩
theorem c502tll_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tll.values = true := by
  decide +kernel
theorem c502tlr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tlr.values = true := by
  decide +kernel
theorem c502tl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569222507700) c502tll c502tlr (by decide +kernel) c502tll_closed c502tlr_closed
theorem c502trl_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trl.values = true := by
  decide +kernel
theorem c502trr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502trr.values = true := by
  decide +kernel
theorem c502tr_closed : every (GhostNGram.checkLocal c502M c502S 2) c502tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 737358990) c502trl c502trr (by decide +kernel) c502trl_closed c502trr_closed
theorem c502t_closed : every (GhostNGram.checkLocal c502M c502S 2) c502t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107387029) c502tl c502tr (by decide +kernel) c502tl_closed c502tr_closed
noncomputable def c502 : VerifiedNonhalting4 := ⟨c502M,
  GhostNGram.check_neverHalts c502M c502S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c502t_closed)⟩
noncomputable def c503M : Machine 4 := unpackMachine4 15417077577
noncomputable def c503tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffd0fff400fd3c3f7f0fd3c0c7f031000c0f0fcfc3f000f1
noncomputable def c503tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fffcffc303ffc0fc33ff0cff8f3feffff7f0320c0fbf3fe
noncomputable def c503t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c503tl c503tr
noncomputable def c503S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c503t⟩
theorem c503tl_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tl.values = true := by
  decide +kernel
theorem c503tr_closed : every (GhostNGram.checkLocal c503M c503S 2) c503tr.values = true := by
  decide +kernel
theorem c503t_closed : every (GhostNGram.checkLocal c503M c503S 2) c503t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c503tl c503tr (by decide +kernel) c503tl_closed c503tr_closed
noncomputable def c503 : VerifiedNonhalting4 := ⟨c503M,
  GhostNGram.check_neverHalts c503M c503S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c503t_closed)⟩
noncomputable def c504M : Machine 4 := unpackMachine4 15417077597
noncomputable def c504t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff30ffc3230fbc3f33f40f103f7cfc00c0cfcf0c7cfd
noncomputable def c504S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c504t⟩
theorem c504t_closed : every (GhostNGram.checkLocal c504M c504S 1) c504t.values = true := by
  decide +kernel
noncomputable def c504 : VerifiedNonhalting4 := ⟨c504M,
  GhostNGram.check_neverHalts c504M c504S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c504t_closed)⟩
noncomputable def c505M : Machine 4 := unpackMachine4 15481397217
noncomputable def c505tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7c3d03f4cfd03c4cf100c3030f0c7cf1
noncomputable def c505tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc0330ffc3ff0f8cfefff7c3230fbcfe
noncomputable def c505t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c505tl c505tr
noncomputable def c505S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c505t⟩
theorem c505tl_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tl.values = true := by
  decide +kernel
theorem c505tr_closed : every (GhostNGram.checkLocal c505M c505S 1) c505tr.values = true := by
  decide +kernel
theorem c505t_closed : every (GhostNGram.checkLocal c505M c505S 1) c505t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c505tl c505tr (by decide +kernel) c505tl_closed c505tr_closed
noncomputable def c505 : VerifiedNonhalting4 := ⟨c505M,
  GhostNGram.check_neverHalts c505M c505S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c505t_closed)⟩
noncomputable def c506M : Machine 4 := unpackMachine4 16121397217
noncomputable def c506tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4cfdf3f43fd03c7c3d00c3c30f0c40fd
noncomputable def c506tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff30ffc3f33ffcfef0c8c3e33fbc33
noncomputable def c506t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c506tl c506tr
noncomputable def c506S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c506t⟩
theorem c506tl_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tl.values = true := by
  decide +kernel
theorem c506tr_closed : every (GhostNGram.checkLocal c506M c506S 1) c506tr.values = true := by
  decide +kernel
theorem c506t_closed : every (GhostNGram.checkLocal c506M c506S 1) c506t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c506tl c506tr (by decide +kernel) c506tl_closed c506tr_closed
noncomputable def c506 : VerifiedNonhalting4 := ⟨c506M,
  GhostNGram.check_neverHalts c506M c506S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c506t_closed)⟩
noncomputable def c507M : Machine 4 := unpackMachine4 16695477597
noncomputable def c507t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e30fc0fd00c0c3c03c7c02
noncomputable def c507S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c507t⟩
theorem c507t_closed : every (GhostNGram.checkLocal c507M c507S 1) c507t.values = true := by
  decide +kernel
noncomputable def c507 : VerifiedNonhalting4 := ⟨c507M,
  GhostNGram.check_neverHalts c507M c507S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c507t_closed)⟩
noncomputable def c508M : Machine 4 := unpackMachine4 16697077597
noncomputable def c508tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdf0cbcfd0ff4ffd03c40fd00c0cfcf3f0cfd
noncomputable def c508tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff30ffc3ff0f8cfef3f8cff
noncomputable def c508t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c508tl c508tr
noncomputable def c508S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c508t⟩
theorem c508tl_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tl.values = true := by
  decide +kernel
theorem c508tr_closed : every (GhostNGram.checkLocal c508M c508S 1) c508tr.values = true := by
  decide +kernel
theorem c508t_closed : every (GhostNGram.checkLocal c508M c508S 1) c508t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c508tl c508tr (by decide +kernel) c508tl_closed c508tr_closed
noncomputable def c508 : VerifiedNonhalting4 := ⟨c508M,
  GhostNGram.check_neverHalts c508M c508S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c508t_closed)⟩
noncomputable def c509M : Machine 4 := unpackMachine4 18358517377
noncomputable def c509t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c0fd00c0c0c03c403e
noncomputable def c509S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c509t⟩
theorem c509t_closed : every (GhostNGram.checkLocal c509M c509S 1) c509t.values = true := by
  decide +kernel
noncomputable def c509 : VerifiedNonhalting4 := ⟨c509M,
  GhostNGram.check_neverHalts c509M c509S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c509t_closed)⟩
noncomputable def c510M : Machine 4 := unpackMachine4 18358517577
noncomputable def c510tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd03f43fd3ff40f100c0c3cf0f03f1
noncomputable def c510tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc0303f8cfef3f8c3f
noncomputable def c510t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c510tl c510tr
noncomputable def c510S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c510t⟩
theorem c510tl_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tl.values = true := by
  decide +kernel
theorem c510tr_closed : every (GhostNGram.checkLocal c510M c510S 1) c510tr.values = true := by
  decide +kernel
theorem c510t_closed : every (GhostNGram.checkLocal c510M c510S 1) c510t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c510tl c510tr (by decide +kernel) c510tl_closed c510tr_closed
noncomputable def c510 : VerifiedNonhalting4 := ⟨c510M,
  GhostNGram.check_neverHalts c510M c510S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c510t_closed)⟩
noncomputable def c511M : Machine 4 := unpackMachine4 18998517377
noncomputable def c511t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fcf3ff3cfc33fccfff30cf80fd30f8fcc00c0ccc03c4f3e
noncomputable def c511S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c511t⟩
theorem c511t_closed : every (GhostNGram.checkLocal c511M c511S 1) c511t.values = true := by
  decide +kernel
noncomputable def c511 : VerifiedNonhalting4 := ⟨c511M,
  GhostNGram.check_neverHalts c511M c511S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c511t_closed)⟩
noncomputable def c512M : Machine 4 := unpackMachine4 18998517577
noncomputable def c512tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83fd3ff7ffd03c43f100c0cfcf3f00fd
noncomputable def c512tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffff0ccc3f0ff8ffefffbc3f
noncomputable def c512t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c512tl c512tr
noncomputable def c512S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c512t⟩
theorem c512tl_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tl.values = true := by
  decide +kernel
theorem c512tr_closed : every (GhostNGram.checkLocal c512M c512S 1) c512tr.values = true := by
  decide +kernel
theorem c512t_closed : every (GhostNGram.checkLocal c512M c512S 1) c512t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c512tl c512tr (by decide +kernel) c512tl_closed c512tr_closed
noncomputable def c512 : VerifiedNonhalting4 := ⟨c512M,
  GhostNGram.check_neverHalts c512M c512S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c512t_closed)⟩
noncomputable def c513M : Machine 4 := unpackMachine4 20535157357
noncomputable def c513tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd0cc40f103f40cc00c0cf03fc03cc
noncomputable def c513tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccffcffcc3f3f08c3ec0ff0ff
noncomputable def c513t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c513tl c513tr
noncomputable def c513S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c513t⟩
theorem c513tl_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tl.values = true := by
  decide +kernel
theorem c513tr_closed : every (GhostNGram.checkLocal c513M c513S 1) c513tr.values = true := by
  decide +kernel
theorem c513t_closed : every (GhostNGram.checkLocal c513M c513S 1) c513t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c513tl c513tr (by decide +kernel) c513tl_closed c513tr_closed
noncomputable def c513 : VerifiedNonhalting4 := ⟨c513M,
  GhostNGram.check_neverHalts c513M c513S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c513t_closed)⟩
noncomputable def c514M : Machine 4 := unpackMachine4 20534837377
noncomputable def c514t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0c08c3e03c403003300fd
noncomputable def c514S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c514t⟩
theorem c514t_closed : every (GhostNGram.checkLocal c514M c514S 1) c514t.values = true := by
  decide +kernel
noncomputable def c514 : VerifiedNonhalting4 := ⟨c514M,
  GhostNGram.check_neverHalts c514M c514S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c514t_closed)⟩
noncomputable def c515M : Machine 4 := unpackMachine4 20536437377
noncomputable def c515tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc80fd33f40f100c00cc3330cf1
noncomputable def c515tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f3cfff3ef0f833e3cf8c3f
noncomputable def c515t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c515tl c515tr
noncomputable def c515S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c515t⟩
theorem c515tl_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tl.values = true := by
  decide +kernel
theorem c515tr_closed : every (GhostNGram.checkLocal c515M c515S 1) c515tr.values = true := by
  decide +kernel
theorem c515t_closed : every (GhostNGram.checkLocal c515M c515S 1) c515t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c515tl c515tr (by decide +kernel) c515tl_closed c515tr_closed
noncomputable def c515 : VerifiedNonhalting4 := ⟨c515M,
  GhostNGram.check_neverHalts c515M c515S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c515t_closed)⟩
noncomputable def c516M : Machine 4 := unpackMachine4 20662517397
noncomputable def c516t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30f830303c403003300fd
noncomputable def c516S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c516t⟩
theorem c516t_closed : every (GhostNGram.checkLocal c516M c516S 1) c516t.values = true := by
  decide +kernel
noncomputable def c516 : VerifiedNonhalting4 := ⟨c516M,
  GhostNGram.check_neverHalts c516M c516S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c516t_closed)⟩
noncomputable def c517M : Machine 4 := unpackMachine4 21302517397
noncomputable def c517tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f8ffd30f8cfd3fc40fd0ff4cf13f300f1333003003c00cc0f303f1
noncomputable def c517tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffff3fcffffcfc33f3cfccff30ffffe0ccfcfefcf8cfe3ffbc3f
noncomputable def c517t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c517tl c517tr
noncomputable def c517S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c517t⟩
theorem c517tl_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tl.values = true := by
  decide +kernel
theorem c517tr_closed : every (GhostNGram.checkLocal c517M c517S 1) c517tr.values = true := by
  decide +kernel
theorem c517t_closed : every (GhostNGram.checkLocal c517M c517S 1) c517t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c517tl c517tr (by decide +kernel) c517tl_closed c517tr_closed
noncomputable def c517 : VerifiedNonhalting4 := ⟨c517M,
  GhostNGram.check_neverHalts c517M c517S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c517t_closed)⟩
noncomputable def c518M : Machine 4 := unpackMachine4 20534837577
noncomputable def c518t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f08c3e03c403003f00fd
noncomputable def c518S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c518t⟩
theorem c518t_closed : every (GhostNGram.checkLocal c518M c518S 1) c518t.values = true := by
  decide +kernel
noncomputable def c518 : VerifiedNonhalting4 := ⟨c518M,
  GhostNGram.check_neverHalts c518M c518S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c518t_closed)⟩
noncomputable def c519M : Machine 4 := unpackMachine4 20536437577
noncomputable def c519tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff43f103f4cfd0ff0ffc00c00fc33f00f1
noncomputable def c519tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff3ff8c3f30f8cfe0ffbc3f
noncomputable def c519t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c519tl c519tr
noncomputable def c519S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c519t⟩
theorem c519tl_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tl.values = true := by
  decide +kernel
theorem c519tr_closed : every (GhostNGram.checkLocal c519M c519S 1) c519tr.values = true := by
  decide +kernel
theorem c519t_closed : every (GhostNGram.checkLocal c519M c519S 1) c519t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c519tl c519tr (by decide +kernel) c519tl_closed c519tr_closed
noncomputable def c519 : VerifiedNonhalting4 := ⟨c519M,
  GhostNGram.check_neverHalts c519M c519S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c519t_closed)⟩
noncomputable def c520M : Machine 4 := unpackMachine4 20662517597
noncomputable def c520t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f30f83c303c403003f00fd
noncomputable def c520S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c520t⟩
theorem c520t_closed : every (GhostNGram.checkLocal c520M c520S 1) c520t.values = true := by
  decide +kernel
noncomputable def c520 : VerifiedNonhalting4 := ⟨c520M,
  GhostNGram.check_neverHalts c520M c520S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c520t_closed)⟩
noncomputable def c521M : Machine 4 := unpackMachine4 21302517597
noncomputable def c521tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff40f10fc40fd33f03fc00c03f003f0ffc
noncomputable def c521tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff0fccc3f30f8cfe3ffbc3f
noncomputable def c521t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c521tl c521tr
noncomputable def c521S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c521t⟩
theorem c521tl_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tl.values = true := by
  decide +kernel
theorem c521tr_closed : every (GhostNGram.checkLocal c521M c521S 1) c521tr.values = true := by
  decide +kernel
theorem c521t_closed : every (GhostNGram.checkLocal c521M c521S 1) c521t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c521tl c521tr (by decide +kernel) c521tl_closed c521tr_closed
noncomputable def c521 : VerifiedNonhalting4 := ⟨c521M,
  GhostNGram.check_neverHalts c521M c521S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c521t_closed)⟩
noncomputable def c522M : Machine 4 := unpackMachine4 24438517257
noncomputable def c522tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff403d03f4cfd0f300f100c30300330cf1
noncomputable def c522tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffcc3ff0f8c030f0fc3f
noncomputable def c522t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c522tl c522tr
noncomputable def c522S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c522t⟩
theorem c522tl_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tl.values = true := by
  decide +kernel
theorem c522tr_closed : every (GhostNGram.checkLocal c522M c522S 1) c522tr.values = true := by
  decide +kernel
theorem c522t_closed : every (GhostNGram.checkLocal c522M c522S 1) c522t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c522tl c522tr (by decide +kernel) c522tl_closed c522tr_closed
noncomputable def c522 : VerifiedNonhalting4 := ⟨c522M,
  GhostNGram.check_neverHalts c522M c522S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c522t_closed)⟩
noncomputable def c523M : Machine 4 := unpackMachine4 24438517277
noncomputable def c523t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30f83c330fc0fd00c00cc03c403e
noncomputable def c523S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c523t⟩
theorem c523t_closed : every (GhostNGram.checkLocal c523M c523S 1) c523t.values = true := by
  decide +kernel
noncomputable def c523 : VerifiedNonhalting4 := ⟨c523M,
  GhostNGram.check_neverHalts c523M c523S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c523t_closed)⟩
noncomputable def c524M : Machine 4 := unpackMachine4 24438517457
noncomputable def c524tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4ffd30f40fd33f40f133c40fc00c30300ff3cf1
noncomputable def c524tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3ff0fbc030f0c0ff
noncomputable def c524t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c524tl c524tr
noncomputable def c524S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c524t⟩
theorem c524tl_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tl.values = true := by
  decide +kernel
theorem c524tr_closed : every (GhostNGram.checkLocal c524M c524S 1) c524tr.values = true := by
  decide +kernel
theorem c524t_closed : every (GhostNGram.checkLocal c524M c524S 1) c524t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c524tl c524tr (by decide +kernel) c524tl_closed c524tr_closed
noncomputable def c524 : VerifiedNonhalting4 := ⟨c524M,
  GhostNGram.check_neverHalts c524M c524S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c524t_closed)⟩
noncomputable def c525M : Machine 4 := unpackMachine4 24438517477
noncomputable def c525t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c330fc0fd00c00fc03c4c3e
noncomputable def c525S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c525t⟩
theorem c525t_closed : every (GhostNGram.checkLocal c525M c525S 1) c525t.values = true := by
  decide +kernel
noncomputable def c525 : VerifiedNonhalting4 := ⟨c525M,
  GhostNGram.check_neverHalts c525M c525S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c525t_closed)⟩
noncomputable def c526M : Machine 4 := unpackMachine4 24502517217
noncomputable def c526t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xff0f0cc3f03f403003c4c3e
noncomputable def c526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c526t⟩
theorem c526t_closed : every (GhostNGram.checkLocal c526M c526S 1) c526t.values = true := by
  decide +kernel
noncomputable def c526 : VerifiedNonhalting4 := ⟨c526M,
  GhostNGram.check_neverHalts c526M c526S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c526t_closed)⟩
noncomputable def c527M : Machine 4 := unpackMachine4 25078517257
noncomputable def c527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3ef3f73fdc3f703d03f4cfd03c4fccff30ccc00c3c30f3330f1
noncomputable def c527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff03fcc3ff0fcff30fcf3f3ffcf0ff
noncomputable def c527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c527tl c527tr
noncomputable def c527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c527t⟩
theorem c527tl_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tl.values = true := by
  decide +kernel
theorem c527tr_closed : every (GhostNGram.checkLocal c527M c527S 1) c527tr.values = true := by
  decide +kernel
theorem c527t_closed : every (GhostNGram.checkLocal c527M c527S 1) c527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c527tl c527tr (by decide +kernel) c527tl_closed c527tr_closed
noncomputable def c527 : VerifiedNonhalting4 := ⟨c527M,
  GhostNGram.check_neverHalts c527M c527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c527t_closed)⟩
noncomputable def c528M : Machine 4 := unpackMachine4 25078517277
noncomputable def c528tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc3e33f4ffdc0f8cf13fc4fcc00c0ccc03c40fd
noncomputable def c528tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffffef3fb3fe0fcc0ff
noncomputable def c528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c528tl c528tr
noncomputable def c528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c528t⟩
theorem c528tl_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tl.values = true := by
  decide +kernel
theorem c528tr_closed : every (GhostNGram.checkLocal c528M c528S 1) c528tr.values = true := by
  decide +kernel
theorem c528t_closed : every (GhostNGram.checkLocal c528M c528S 1) c528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c528tl c528tr (by decide +kernel) c528tl_closed c528tr_closed
noncomputable def c528 : VerifiedNonhalting4 := ⟨c528M,
  GhostNGram.check_neverHalts c528M c528S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c528t_closed)⟩
noncomputable def c529M : Machine 4 := unpackMachine4 25078517457
noncomputable def c529tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff40fd33f7cfd3ff00f100c3c3033f3c3d
noncomputable def c529tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc3f330fccff
noncomputable def c529t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c529tl c529tr
noncomputable def c529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c529t⟩
theorem c529tl_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tl.values = true := by
  decide +kernel
theorem c529tr_closed : every (GhostNGram.checkLocal c529M c529S 1) c529tr.values = true := by
  decide +kernel
theorem c529t_closed : every (GhostNGram.checkLocal c529M c529S 1) c529t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c529tl c529tr (by decide +kernel) c529tl_closed c529tr_closed
noncomputable def c529 : VerifiedNonhalting4 := ⟨c529M,
  GhostNGram.check_neverHalts c529M c529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c529t_closed)⟩
noncomputable def c530M : Machine 4 := unpackMachine4 25078517477
noncomputable def c530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f8ffd30fbc3e03c40fd00c0cfc3ff0cfd
noncomputable def c530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0ff0fccc3ff0fccff
noncomputable def c530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c530tl c530tr
noncomputable def c530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c530t⟩
theorem c530tl_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tl.values = true := by
  decide +kernel
theorem c530tr_closed : every (GhostNGram.checkLocal c530M c530S 1) c530tr.values = true := by
  decide +kernel
theorem c530t_closed : every (GhostNGram.checkLocal c530M c530S 1) c530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c530tl c530tr (by decide +kernel) c530tl_closed c530tr_closed
noncomputable def c530 : VerifiedNonhalting4 := ⟨c530M,
  GhostNGram.check_neverHalts c530M c530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c530t_closed)⟩
noncomputable def c531M : Machine 4 := unpackMachine4 25142517217
noncomputable def c531t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33ffc3f03ffcff0fccffd30f80fd00c00f133f4c3f
noncomputable def c531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c531t⟩
theorem c531t_closed : every (GhostNGram.checkLocal c531M c531S 1) c531t.values = true := by
  decide +kernel
noncomputable def c531 : VerifiedNonhalting4 := ⟨c531M,
  GhostNGram.check_neverHalts c531M c531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c531t_closed)⟩
noncomputable def c532M : Machine 4 := unpackMachine4 1334709297
noncomputable def c532t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0f08c3e03c403003300fd
noncomputable def c532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c532t⟩
theorem c532t_closed : every (GhostNGram.checkLocal c532M c532S 1) c532t.values = true := by
  decide +kernel
noncomputable def c532 : VerifiedNonhalting4 := ⟨c532M,
  GhostNGram.check_neverHalts c532M c532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c532t_closed)⟩
noncomputable def c533M : Machine 4 := unpackMachine4 2614709297
noncomputable def c533tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1a096ddbb406825afde1872096bf78550c00099b500000025a561828003a99860a0025b5790c000028154380026130d0c0000281019496de0d00000000180c14c00006000030009834871496de0d00000003281
noncomputable def c533tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xe2a004b717e1c80000c2732a004b717f8a80133e625438dbb5508ca80133e6201a0000309f90d812dbbee43004b5e58d0d812dbbec16a000123a1828000302000004b4c08002800048e343004b5e5800336ed542
noncomputable def c533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2321469372141) c533tl c533tr
noncomputable def c533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x4b6e04b40048000), (unpackWindows 12 3 5 0x5439c860d0c4390e2a06540068438a0194001a1828000), c533t⟩
theorem c533tl_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tl.values = true := by
  decide +kernel
theorem c533tr_closed : every (GhostNGram.checkLocal c533M c533S 2) c533tr.values = true := by
  decide +kernel
theorem c533t_closed : every (GhostNGram.checkLocal c533M c533S 2) c533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2321469372141) c533tl c533tr (by decide +kernel) c533tl_closed c533tr_closed
noncomputable def c533 : VerifiedNonhalting4 := ⟨c533M,
  GhostNGram.check_neverHalts c533M c533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c533t_closed)⟩
noncomputable def c534M : Machine 4 := unpackMachine4 3894709297
noncomputable def c534t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c230f80fd00c00cc03c4002
noncomputable def c534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c534t⟩
theorem c534t_closed : every (GhostNGram.checkLocal c534M c534S 1) c534t.values = true := by
  decide +kernel
noncomputable def c534 : VerifiedNonhalting4 := ⟨c534M,
  GhostNGram.check_neverHalts c534M c534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c534t_closed)⟩
noncomputable def c535M : Machine 4 := unpackMachine4 7734709297
noncomputable def c535t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0f08c3e03c403003300fd
noncomputable def c535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c535t⟩
theorem c535t_closed : every (GhostNGram.checkLocal c535M c535S 1) c535t.values = true := by
  decide +kernel
noncomputable def c535 : VerifiedNonhalting4 := ⟨c535M,
  GhostNGram.check_neverHalts c535M c535S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c535t_closed)⟩
noncomputable def c536M : Machine 4 := unpackMachine4 9014709297
noncomputable def c536tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x32f096d60d30bc0009834000c96d60d0003000983400000000600cbc0000180c2f00000600cbc0009834
noncomputable def c536tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc005970400025af999000156be6640000003281000d56d60d0cbc55b5834c2f156d60d00000009695
noncomputable def c536tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3349040289844) c536tlll c536tllr
noncomputable def c536tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x196000e784065d5b56cd5e1756d5b35785a5b56cd000096d5b34065a5b56cd000156d5b3406580096cd32f156d97070bc55b65c1c2f096d97070bc00165c1000c96d9704cbc25b65c1000d56d970578580096cd
noncomputable def c536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 875099678145) c536tll c536tlr
noncomputable def c536trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2604b6af8cbc36ad7aec2f0dab5ebb0bc012d7ae000c04b5eb8cbc012d7ae000cdab5eb8cb9800048e0000dab4c08002800048e5e1756be784065a5af9e15e1696be784065d5af9e1000004b4c0b0b9800048e
noncomputable def c536trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x5e20dab6d5d788012db5701a0dab6d5d7880000b275e16dab71680680000b2701a004b6d5d785812dc5a5e160003168065812dc5ac2e6dab6afb0b9812dabe0026dab6af8cb9b6adabe01960003168065b6adc5a
noncomputable def c536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 874429733566) c536trl c536trr
noncomputable def c536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1616384113121) c536tl c536tr
noncomputable def c536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2adaa5b56d5a04b40048000), (unpackWindows 6 3 5 0x30bc19785e16032c0030000), c536t⟩
theorem c536tlll_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tlll.values = true := by
  decide +kernel
theorem c536tllr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tllr.values = true := by
  decide +kernel
theorem c536tll_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3349040289844) c536tlll c536tllr (by decide +kernel) c536tlll_closed c536tllr_closed
theorem c536tlr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tlr.values = true := by
  decide +kernel
theorem c536tl_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 875099678145) c536tll c536tlr (by decide +kernel) c536tll_closed c536tlr_closed
theorem c536trl_closed : every (GhostNGram.checkLocal c536M c536S 2) c536trl.values = true := by
  decide +kernel
theorem c536trr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536trr.values = true := by
  decide +kernel
theorem c536tr_closed : every (GhostNGram.checkLocal c536M c536S 2) c536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 874429733566) c536trl c536trr (by decide +kernel) c536trl_closed c536trr_closed
theorem c536t_closed : every (GhostNGram.checkLocal c536M c536S 2) c536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1616384113121) c536tl c536tr (by decide +kernel) c536tl_closed c536tr_closed
noncomputable def c536 : VerifiedNonhalting4 := ⟨c536M,
  GhostNGram.check_neverHalts c536M c536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c536t_closed)⟩
noncomputable def c537M : Machine 4 := unpackMachine4 10294709297
noncomputable def c537t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3c230f80fd00c00cc03c4002
noncomputable def c537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c537t⟩
theorem c537t_closed : every (GhostNGram.checkLocal c537M c537S 1) c537t.values = true := by
  decide +kernel
noncomputable def c537 : VerifiedNonhalting4 := ⟨c537M,
  GhostNGram.check_neverHalts c537M c537S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c537t_closed)⟩
noncomputable def c538M : Machine 4 := unpackMachine4 14134709297
noncomputable def c538t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c230f80f100c0c3003300fd
noncomputable def c538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c538t⟩
theorem c538t_closed : every (GhostNGram.checkLocal c538M c538S 1) c538t.values = true := by
  decide +kernel
noncomputable def c538 : VerifiedNonhalting4 := ⟨c538M,
  GhostNGram.check_neverHalts c538M c538S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c538t_closed)⟩
noncomputable def c539M : Machine 4 := unpackMachine4 15414709297
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd03f43f130f4cfd33c4c3103c40cc00c30300f33cf1
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0fffffe0ff8ffe00ffc3e03f83c2fff7c0230f8cfe
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 16694709297
noncomputable def c540tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43f103f4cfd0f300f100c30300330cf1
noncomputable def c540tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ff803f03fccfe0f08c3ef0f83fe
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c540t⟩
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tl.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 1) c540tr.values = true := by
  decide +kernel
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 1) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 20534709297
noncomputable def c541t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fccfe0f08c3e3ff80fd03c43f1033003003c03f00f303fd
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c541t⟩
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 1) c541t.values = true := by
  decide +kernel
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 21814709297
noncomputable def c542t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0f08c3e03c403003300fd
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c542t⟩
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 1) c542t.values = true := by
  decide +kernel
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 1334709497
noncomputable def c543tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28fa4db37b40000000ca040034db37b433e896cded28fa25b37b433e936cded0cfa00097b4a3e80025ed28fa000018000000000600cfa0000180000c0025ed000325b37b4
noncomputable def c543tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19e0025b75f4780096dd7d1e96aef44067cdabbd17d1f36aef440678003bd17d1e000ef4400025b36c5000096ae2640004dab899000136cdb14067a5abbd1
noncomputable def c543tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38549) c543tll c543tlr
noncomputable def c543trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8b66d9ae33eed9b66b8cfb812d9aea3ee0001238008812d9aea3ee04b66b8000366d302000a0001239f47cdb36dd7d1e96cdb74067cdb36dd000004b4c08cfb800048e
noncomputable def c543trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x19ed9b693df47b66da4f7d1e000289c067812da4f7d1e04b693ccfa366d5bea3e8d9b56fa8fa012d5be000c04b56f8cfa012d5be000cd9b56f80678000a27
noncomputable def c543tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2816347658670) c543trl c543trr
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27822601949) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26d9a5b36cda04b40048000), (unpackWindows 6 3 5 0x28fa19f47d1e033c0030000), c543t⟩
theorem c543tll_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tll.values = true := by
  decide +kernel
theorem c543tlr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tlr.values = true := by
  decide +kernel
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38549) c543tll c543tlr (by decide +kernel) c543tll_closed c543tlr_closed
theorem c543trl_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trl.values = true := by
  decide +kernel
theorem c543trr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543trr.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 2) c543tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2816347658670) c543trl c543trr (by decide +kernel) c543trl_closed c543trr_closed
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 2) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27822601949) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 2614709497
noncomputable def c544tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe4700000a040000003281e47976de33391e25b78cc347976de330d1c0000281e47800263300035db78b43478002633000300098b4000000006030530000180000c96de2d0d1e25b78cc
noncomputable def c544tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1a296bf7863c8a5afde101a376ddb5638280096d5000176ddb563c8ddb76d5347176de6d4d1c25b79b5e47096de6d4d1c00099b58e0a000ea640005daba99e47000266d791c5db79b5
noncomputable def c544tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38549) c544tll c544tlr
noncomputable def c544trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xe46adbb6eb8d1d812dbbe002adbb6eb8d1c012d796e47004b5e58d1ab6edbae000a0001238000012d3020000dbb4c0a3c8ddabaf18f2296ddbb4068ddabaf18e0a0000c0b05a800048e
noncomputable def c544trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x68b6edc5f8f22dbb717c068812dc5f01a2000309e3c88000c278f2204b717e3c88133e6201a2dbcf98b91e36ed5c6000cdbb5718d1e36ed5c601a204cf98a3c8b6f3e62
noncomputable def c544tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3924930255806) c544trl c544trr
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28091053805) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2edba5b76dda04b40048000), (unpackWindows 9 3 5 0x723c3479c8e0d1c479101a2001a3828000), c544t⟩
theorem c544tll_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tll.values = true := by
  decide +kernel
theorem c544tlr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tlr.values = true := by
  decide +kernel
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38549) c544tll c544tlr (by decide +kernel) c544tll_closed c544tlr_closed
theorem c544trl_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trl.values = true := by
  decide +kernel
theorem c544trr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544trr.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 2) c544tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3924930255806) c544trl c544trr (by decide +kernel) c544trl_closed c544trr_closed
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 2) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28091053805) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 3894709497
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3e303f3c2c0083c23f0b0f103f70fc00c00fc03c70fd
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 10294709497
noncomputable def c546t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c03e30f80fd00c00fc03c43c2
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c546t⟩
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  decide +kernel
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 14134709497
noncomputable def c547tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbc6e3cb6390d1b80038e4bc6e000e390d1b8f2d8e4000c00262f00030f358bc00000000602f158000180346e000060000337358bc
noncomputable def c547tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x688003cdd8de2000f2b40000f357cd0000dcd5f340000f2d999bc6edcb6390000000328100000025e54000372d999
noncomputable def c547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 900793030884) c547tll c547tlr
noncomputable def c547trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x346e01e5b180098079ab6002796e6ad800300796c6000004bcc0800066af3028de23cb7374068b72dcdd8de2dcb7374002800048e
noncomputable def c547trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x68e5b9bd78de201e6ede378e5b9bb701a201e6f5e378800058f000d96e5b18d1be5b96c6bc6f96e5b180688000ba7
noncomputable def c547tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3237197878982) c547trl c547trr
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 28067421405) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x65b900f2dcd479ab72d1e5a00240018000), (unpackWindows 6 3 5 0x2f1b9a378de203440030000), c547t⟩
theorem c547tll_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tll.values = true := by
  decide +kernel
theorem c547tlr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tlr.values = true := by
  decide +kernel
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 900793030884) c547tll c547tlr (by decide +kernel) c547tll_closed c547tlr_closed
theorem c547trl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trl.values = true := by
  decide +kernel
theorem c547trr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547trr.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3237197878982) c547trl c547trr (by decide +kernel) c547trl_closed c547trr_closed
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 28067421405) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 15414709497
noncomputable def c548tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd03f43f1f0f4cfd33c7c3103c40fc00c30300ff3cf1
noncomputable def c548tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3fffffe0ff8ffe30ffc3e33f83c2fff7c0230fbcfe
noncomputable def c548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c548tl c548tr
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c548t⟩
theorem c548tl_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tl.values = true := by
  decide +kernel
theorem c548tr_closed : every (GhostNGram.checkLocal c548M c548S 1) c548tr.values = true := by
  decide +kernel
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c548tl c548tr (by decide +kernel) c548tl_closed c548tr_closed
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 16694709497
noncomputable def c549tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fd3ff4cfd0fc40fdf3f40f133c40fc00c30300ff3cf1
noncomputable def c549tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33fcfff3ffbffe30fccfef3f8c3ef0083c2f0f83fe
noncomputable def c549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c549tl c549tr
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c549t⟩
theorem c549tl_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tl.values = true := by
  decide +kernel
theorem c549tr_closed : every (GhostNGram.checkLocal c549M c549S 1) c549tr.values = true := by
  decide +kernel
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c549tl c549tr (by decide +kernel) c549tl_closed c549tr_closed
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 20534709497
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f08c3e03c403003f00fd
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 21814709497
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc3f0f08c3e03c403003f00fd
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 23094709497
noncomputable def c552t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fc3fe03f8cfe3ff83c203f43fd03c403003f03fc0fc4c3e
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c552t⟩
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  decide +kernel
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 2679189217
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc203f70fd300b0f100c003103c403d
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033cc3e0f0b3c23f0b003
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 3319189217
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0200f40fdc3f40f100c0c3000c70f1
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfc0cc00f033cfc2c3083c2cf08c3e
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 3895189217
noncomputable def c555t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf00f8c3e03f403003c43c2
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c555t⟩
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  decide +kernel
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 5239189217
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003c3c200c00f103f4c3e
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 5879189217
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8033003c0fd00c0c3003c43c2
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 9079189217
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f7f3103c70f10cc733100c0c31f0c4f31
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc3ec00f00fcf08fc2330bcc20f0bfc2
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 9719189217
noncomputable def c559tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdfcc40f1c3c4331ccc4c3100c0c30f0c4f31
noncomputable def c559tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33cc3ec0cf00fcf08fc2330bcc20f0bfc2
noncomputable def c559t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c559tl c559tr
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c559t⟩
theorem c559tl_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tl.values = true := by
  decide +kernel
theorem c559tr_closed : every (GhostNGram.checkLocal c559M c559S 1) c559tr.values = true := by
  decide +kernel
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c559tl c559tr (by decide +kernel) c559tl_closed c559tr_closed
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 15415189217
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fccfe30f80fe0ff8ffd33f43fd30f403003c43f103f43c2
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 16695189217
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80ff03f403003c43c2
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 18039189217
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf08c3e3ff7cfd0ff7ffd03f7cf10fc40f100c303033c4cfd
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffcff03fccff0fffc0330fcffe33f83fefffbc3f
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 18679189217
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf08c3e0ff4ffdfff40fd33f40f100c3c300fc7cfd
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffcc3ff0ffffe0ff8ffef0cc0ff
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 183989217
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0cc3e33f8ffe03f43fd00c00f10fc43c2
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 823989217
noncomputable def c565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03f4cfd0ff43f100c00f133c4ff1
noncomputable def c565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefffbcfe30fbc3e33f83fe
noncomputable def c565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c565tl c565tr
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565tl_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tl.values = true := by
  decide +kernel
theorem c565tr_closed : every (GhostNGram.checkLocal c565M c565S 1) c565tr.values = true := by
  decide +kernel
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c565tl c565tr (by decide +kernel) c565tl_closed c565tr_closed
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 1336309297
noncomputable def c566t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ec03cff20fcb3f2ffcb0f103f7ccc00c0ccc03c70fd
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c566t⟩
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  decide +kernel
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 2616309297
noncomputable def c567tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xfc940000a065f68ef993c6cbe000e550003800993c000000006014538000180d14e00006000768ef993c
noncomputable def c567tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e43be5fd5b2d0003add01e43bc7ba65a28003b9d0000000ca040000009795928a000ee765f90ef1ea9
noncomputable def c567tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1042871747201) c567tll c567tlr
noncomputable def c567tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xfb6401df59c0790000d273b6401df59fed90075fea6cbf7cbdb28ed90075fea97e4000143ff2e8077cc63cb401de258f2e8077cc6000a000123a4a28000382968a0000e08000012f382fc9401de258003df2f6ca
noncomputable def c567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2609476769781) c567tl c567tr
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xef900ee00240018000), (unpackWindows 13 3 5 0x365f3cb52fcbed91db201e52fb4076fe4a000f2d164a28000), c567t⟩
theorem c567tll_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tll.values = true := by
  decide +kernel
theorem c567tlr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tlr.values = true := by
  decide +kernel
theorem c567tl_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1042871747201) c567tll c567tlr (by decide +kernel) c567tll_closed c567tlr_closed
theorem c567tr_closed : every (GhostNGram.checkLocal c567M c567S 2) c567tr.values = true := by
  decide +kernel
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 2) c567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2609476769781) c567tl c567tr (by decide +kernel) c567tl_closed c567tr_closed
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 3896309297
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300fffc8c3ecfc80320fc8ff203f40f1c3c4ccc00c0c30f3330fd
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 7736309297
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c3f230f80f100c0c3033300fd
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 1) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 9016309297
noncomputable def c570tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x32dcc6b19540000000ca04003c6b19543b723ac65532dc8eb19543b731ac6550edc8003954cb72000e5532dc800018000000000600edc8000180000e00264f00038eb1954
noncomputable def c570tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcb731ad9b240768003ae5cb723ad9b24003c6b66c93b731ad9b2400380166c9000e3ad9b24edc800a6c900003ac6a7400046b1a9dcb720029b24edc8eb66c9
noncomputable def c570tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 38805) c570tll c570tlr
noncomputable def c570trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcb7201d62d8003d6358b66e5a00032a800380758b63b7201d62d8000012f382000158d4e08076c6b1ae501da3ac6b95b968eb1ae56e5b1ac6b94002800048e
noncomputable def c570trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1e558d6d1db995635b4701e40002c9c0790075b476e6401d6d1c076d635cda6e5b58d73680768075cdacb7358d62d80768000cda6e5a01d7369b99000050f
noncomputable def c570tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1021353089206) c570trl c570trr
noncomputable def c570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1895825423077) c570tl c570tr
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x158d403ac6b11d6200240018000), (unpackWindows 6 3 5 0x32dc9db96e5a03b40038000), c570t⟩
theorem c570tll_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tll.values = true := by
  decide +kernel
theorem c570tlr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tlr.values = true := by
  decide +kernel
theorem c570tl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 38805) c570tll c570tlr (by decide +kernel) c570tll_closed c570tlr_closed
theorem c570trl_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trl.values = true := by
  decide +kernel
theorem c570trr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570trr.values = true := by
  decide +kernel
theorem c570tr_closed : every (GhostNGram.checkLocal c570M c570S 2) c570tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1021353089206) c570trl c570trr (by decide +kernel) c570trl_closed c570trr_closed
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 2) c570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1895825423077) c570tl c570tr (by decide +kernel) c570tl_closed c570tr_closed
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 10296309297
noncomputable def c571tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd0ff40f10fc40fdffc0ccc00c3c30f3c0fcc
noncomputable def c571tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3cffec03f0cf30f8cfe30c8f320fc83fe
noncomputable def c571t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c571tl c571tr
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c571t⟩
theorem c571tl_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tl.values = true := by
  decide +kernel
theorem c571tr_closed : every (GhostNGram.checkLocal c571M c571S 1) c571tr.values = true := by
  decide +kernel
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c571tl c571tr (by decide +kernel) c571tl_closed c571tr_closed
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 14136309297
noncomputable def c572t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fb03f3fc83f2cfcbff203f40f1c3c4ccc00c0c30f3330fd
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c572t⟩
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  decide +kernel
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 15416309297
noncomputable def c573tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ff30c3103c7ccc00c3c303330fcc
noncomputable def c573tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdc3f4cfdf3f4c3dcfc4ff1ffc40fd
noncomputable def c573tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c573tll c573tlr
noncomputable def c573trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe3fcbff230f83f23ff7ffdf0cb3f2
noncomputable def c573trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fffffb03fc3ff3fe33fbcfe0ff8ffe
noncomputable def c573tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c573trl c573trr
noncomputable def c573t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c573tl c573tr
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c573t⟩
theorem c573tll_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tll.values = true := by
  decide +kernel
theorem c573tlr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tlr.values = true := by
  decide +kernel
theorem c573tl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c573tll c573tlr (by decide +kernel) c573tll_closed c573tlr_closed
theorem c573trl_closed : every (GhostNGram.checkLocal c573M c573S 1) c573trl.values = true := by
  decide +kernel
theorem c573trr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573trr.values = true := by
  decide +kernel
theorem c573tr_closed : every (GhostNGram.checkLocal c573M c573S 1) c573tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c573trl c573trr (by decide +kernel) c573trl_closed c573trr_closed
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c573tl c573tr (by decide +kernel) c573tl_closed c573tr_closed
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 16696309297
noncomputable def c574tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7fcc03c7ccc00c3c303330fcc
noncomputable def c574tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f40fdcfc4ff1ffc70fd
noncomputable def c574tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c574tll c574tlr
noncomputable def c574trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8ff2ffc83f23ff7ffd30cb3f2
noncomputable def c574trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcffef3f83fecffbffe
noncomputable def c574tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c574trl c574trr
noncomputable def c574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c574tl c574tr
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c574t⟩
theorem c574tll_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tll.values = true := by
  decide +kernel
theorem c574tlr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tlr.values = true := by
  decide +kernel
theorem c574tl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c574tll c574tlr (by decide +kernel) c574tll_closed c574tlr_closed
theorem c574trl_closed : every (GhostNGram.checkLocal c574M c574S 1) c574trl.values = true := by
  decide +kernel
theorem c574trr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574trr.values = true := by
  decide +kernel
theorem c574tr_closed : every (GhostNGram.checkLocal c574M c574S 1) c574tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c574trl c574trr (by decide +kernel) c574trl_closed c574trr_closed
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c574tl c574tr (by decide +kernel) c574tl_closed c574tr_closed
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 20536309297
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30ffcffcc3e0ff43f2c0fcfcc03c4ff000c0cf033300fd
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 21816309297
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff4ff103f4cfd03c4cf100c0ccc3f303f1
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfffffec0ff0fff3f83fe30fbc3e33f8ffe
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 1336309497
noncomputable def c577tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xe96adf10003cdab7c4a3e896cded0efa4db37b4a3e936cded0efa00097b4a3e80025ed28fa000018000000000600efa0000180000e0025ed0efa25b37b4
noncomputable def c577tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x7780096dd7d1e0025b75f47a5abbd101df36aef45f47cdabbd101de000ef45f478003bd100000025a5400025ab89d000136ae274077a5abbd1
noncomputable def c577tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c577tll c577tlr
noncomputable def c577trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3beed9b66ba8fbb66d9aea3ee0001238efb812d9aea3ee04b66b80003571382000a0001239f47cdb36dd7d1e96cdb74077cdb36dd000004b4e08efb800048e
noncomputable def c577trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f47812da4f7d1ed9b693df478000a2701de04b68bc077b66da2f3be8d9b56fa8fa366d5be3be804b56fa8fa012d5be000ed9b56f80778000a27
noncomputable def c577tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 940758462) c577trl c577trr
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32117569245) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x9b6696cdb36812d9b5696ac0048000), (unpackWindows 6 3 5 0x28fa1df47d1e03bc0038000), c577t⟩
theorem c577tll_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tll.values = true := by
  decide +kernel
theorem c577tlr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tlr.values = true := by
  decide +kernel
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c577tll c577tlr (by decide +kernel) c577tll_closed c577tlr_closed
theorem c577trl_closed : every (GhostNGram.checkLocal c577M c577S 2) c577trl.values = true := by
  decide +kernel
theorem c577trr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577trr.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 2) c577tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 940758462) c577trl c577trr (by decide +kernel) c577trl_closed c577trr_closed
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 2) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32117569245) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 2616309497
noncomputable def c578tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3cfedbb6750f3fe5ed9d4fcff97b675000380099bc000000006014538000180d14e0000603f3f80039d4
noncomputable def c578tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25e54f3d00002810000000ca04003b6ed9dc3cfe3be6753f3f8ef99d4000f97b6773f350000281
noncomputable def c578tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4346430282196) c578tlll c578tllr
noncomputable def c578tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3cf597b6b77f3d0ef9abdfcf4000eb767f98ef1ea99e8a000ee7400065edb9d0000dbb6e74f3d0ef9abd
noncomputable def c578tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e6dbb6ff4079e5edbfd9fe797b6ff40798ef97f53cf4dbb6b77f3d36edadd01e63bc7ba67f98ef97f5
noncomputable def c578tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4345808476893) c578tlrl c578tlrr
noncomputable def c578tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2654960892829) c578tll c578tlr
noncomputable def c578trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3cf401de258002800048efcd401de2580003db73829a8a0000e0a7a28000382000004bce080005db7382
noncomputable def c578trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf76ddb38f3fbdb76cefcfef6ddb3bf3fdf2f6cefcfa01df318003df2f6ce3cff7cbdb38003bdb76ce
noncomputable def c578trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047569857734) c578trll c578trlr
noncomputable def c578trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9fe77cd7faa7f9ddb5fea01e77cd7faa7f9bdb5feafcff76ddb3a7f98075fea01e6f6d7fa8079ddb5fea
noncomputable def c578trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9fe601df59c079ddb7d379fe776df4dc079bdb7d3701e6000349c079df2fd379fe77cbf4de7f9bdb7d37
noncomputable def c578trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2747034240271) c578trrl c578trrr
noncomputable def c578tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1047936071374) c578trl c578trr
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2747091835901) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x77cddb77b6e01def97b6edcbda00240018000), (unpackWindows 10 3 5 0x3f3f9e7f3cf53fcc079fe6a000f3d166a28000), c578t⟩
theorem c578tlll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlll.values = true := by
  decide +kernel
theorem c578tllr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tllr.values = true := by
  decide +kernel
theorem c578tll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4346430282196) c578tlll c578tllr (by decide +kernel) c578tlll_closed c578tllr_closed
theorem c578tlrl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlrl.values = true := by
  decide +kernel
theorem c578tlrr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlrr.values = true := by
  decide +kernel
theorem c578tlr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4345808476893) c578tlrl c578tlrr (by decide +kernel) c578tlrl_closed c578tlrr_closed
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2654960892829) c578tll c578tlr (by decide +kernel) c578tll_closed c578tlr_closed
theorem c578trll_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trll.values = true := by
  decide +kernel
theorem c578trlr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trlr.values = true := by
  decide +kernel
theorem c578trl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047569857734) c578trll c578trlr (by decide +kernel) c578trll_closed c578trlr_closed
theorem c578trrl_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trrl.values = true := by
  decide +kernel
theorem c578trrr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trrr.values = true := by
  decide +kernel
theorem c578trr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2747034240271) c578trrl c578trrr (by decide +kernel) c578trrl_closed c578trrr_closed
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 2) c578tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1047936071374) c578trl c578trr (by decide +kernel) c578trl_closed c578trr_closed
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 2) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2747091835901) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 3896309497
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0fffc8c3ecfcb0320fc8ff203f40f1c3c4cfc00c0c30f3f30fd
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 9016309497
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd30f4f3d03f40f100c0cfc3ff03f1
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33ccfe30f8f3e03f8ffe
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 10296309497
noncomputable def c581t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f0fc8c3e03c403033f00fd
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  decide +kernel
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 14136309497
noncomputable def c582tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf1a8eed8dc000edbb6330f1a80038dcac6a000e37000380098bc00000000602b1580001803c6a00006000038eed8cc
noncomputable def c582tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1e2000ef5400036ed99d8d62000eeb400000097953c6adbb6372b1ab6ed8dc0000000ca040000eed99d
noncomputable def c582tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2962066692316) c582tll c582tlr
noncomputable def c582trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b1a80776c6000a000123800380776c63c6a01ddb18000012f3828d623bb6f54078b6edbd58d62dbb6f540005db3382
noncomputable def c582trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8d6376deade3588077ab701e376deadc0788000aa73c6b76ddb1ab1addb76c68d62000163c0788077ab7
noncomputable def c582tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037792966) c582trl c582trr
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32362126293) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x176dc03bb6ed1dda00240018000), (unpackWindows 6 3 5 0x2b1a9e358d6203c40038000), c582t⟩
theorem c582tll_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tll.values = true := by
  decide +kernel
theorem c582tlr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tlr.values = true := by
  decide +kernel
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2962066692316) c582tll c582tlr (by decide +kernel) c582tll_closed c582tlr_closed
theorem c582trl_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trl.values = true := by
  decide +kernel
theorem c582trr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582trr.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 2) c582tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037792966) c582trl c582trr (by decide +kernel) c582trl_closed c582trr_closed
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 2) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32362126293) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 15416309497
noncomputable def c583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43fdf0f40fd33f7c3103c4cfc00c3c303ff03f1
noncomputable def c583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fffff3ffbffef0fccfef3f83f2fff7c3230f83fe
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c583t⟩
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  decide +kernel
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 16696309497
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff40f10fc4cfc00c3c303ff00fd
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffefffbc3f33fbcfe0fc8c3ef0f83fe
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 20536309497
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f0fc8c3e03c403033f00fd
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 21816309497
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff40fd33f40f100c0cfc3ff03f1
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3fe0fc8c3e33f8ffe
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 23096309497
noncomputable def c587t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcffe30f8cfef0fc0fd0ff4ffc00c0cfc03c43f2
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c587t⟩
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  decide +kernel
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 2680789217
noncomputable def c588tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f100c3030c0c4cf1
noncomputable def c588tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfdc0f40fdc3f7cfd
noncomputable def c588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c588tll c588tlr
noncomputable def c588trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f8c3ef0f8cfecfc8ff233cbcf20fcbff2
noncomputable def c588trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fc03cff8ffefffbc0f
noncomputable def c588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c588trl c588trr
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c588t⟩
theorem c588tll_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tll.values = true := by
  decide +kernel
theorem c588tlr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tlr.values = true := by
  decide +kernel
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c588tll c588tlr (by decide +kernel) c588tll_closed c588tlr_closed
theorem c588trl_closed : every (GhostNGram.checkLocal c588M c588S 1) c588trl.values = true := by
  decide +kernel
theorem c588trr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588trr.values = true := by
  decide +kernel
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 1) c588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c588trl c588trr (by decide +kernel) c588trl_closed c588trr_closed
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 3320789217
noncomputable def c589tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc40f100c3c30c0c70f1
noncomputable def c589tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfd03f70fd33f43fd
noncomputable def c589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c589tll c589tlr
noncomputable def c589trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fe30f8cfef3f8ff2f3c83f2cfcbff2
noncomputable def c589trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3fc0f3ffbffef0ccccf
noncomputable def c589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c589trl c589trr
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c589t⟩
theorem c589tll_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tll.values = true := by
  decide +kernel
theorem c589tlr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tlr.values = true := by
  decide +kernel
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c589tll c589tlr (by decide +kernel) c589tll_closed c589tlr_closed
theorem c589trl_closed : every (GhostNGram.checkLocal c589M c589S 1) c589trl.values = true := by
  decide +kernel
theorem c589trr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589trr.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 1) c589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c589trl c589trr (by decide +kernel) c589trl_closed c589trr_closed
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 3896789217
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2c0f8cfd0ff4ffd0fc4ff100c00f133c40fd
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cffefff8ccff3f83fef0fb0fe33fb3fe
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 5240789217
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf000fff230fb00fcfcb0fd0fcb0f100c00f103f4ff2
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 5880789217
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc03cccf30f8ff2ffc80330fc80fdc3f40f100c0c30c3c73f2
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 7736789257
noncomputable def c593t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8c3e03c40300c300fd
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c593t⟩
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  decide +kernel
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 7736789457
noncomputable def c594tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff40fd33f43fd33c43f100c033c03c4ff1
noncomputable def c594tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3ffbffe333fcfe30fbc3e33f83fe
noncomputable def c594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c594tl c594tr
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594tl_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tl.values = true := by
  decide +kernel
theorem c594tr_closed : every (GhostNGram.checkLocal c594M c594S 1) c594tr.values = true := by
  decide +kernel
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c594tl c594tr (by decide +kernel) c594tl_closed c594tr_closed
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 15416789217
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcff3ffccfe0fc8c3e3ffbcfd0ff7c3d00c00f103f7ffd
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 16696789217
noncomputable def c596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc83fd3ff40fd00c00f10fc4cfd
noncomputable def c596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33fc3fef0f8cfef3f8ffe
noncomputable def c596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c596tl c596tr
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596tl_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tl.values = true := by
  decide +kernel
theorem c596tr_closed : every (GhostNGram.checkLocal c596M c596S 1) c596tr.values = true := by
  decide +kernel
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c596tl c596tr (by decide +kernel) c596tl_closed c596tr_closed
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 18040789217
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff7ffd33f7cfd0ff7cf10fc40f100c303033c40fd
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0fccfff3fcffefff8cfe30fbc3e0ffbc03
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 18680789217
noncomputable def c598tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd0fcbcfd0ff4ffd0fc40fd00c3c3003c4cfd
noncomputable def c598tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcffffffbc3333f83fe3ffbc3f
noncomputable def c598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c598tl c598tr
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c598t⟩
theorem c598tl_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tl.values = true := by
  decide +kernel
theorem c598tr_closed : every (GhostNGram.checkLocal c598M c598S 1) c598tr.values = true := by
  decide +kernel
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c598tl c598tr (by decide +kernel) c598tl_closed c598tr_closed
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 20536789357
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf233c80f10cf40fd0f30fcc00c00cc3330331
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f33ffcff30ffc3f3fc8c3e3cf8f3f
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 121589257
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3e0f0c3fd03c83f203c403d00c00cc0f300fd
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 121589437
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f10ff0ffcfff00fc33f0c3c00c3c30f0f3cfc
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83c333f83fe3ffbffd0fc83fd33f7cfd3ff4c3e
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 121589457
noncomputable def c602tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f4c3d03f40f100c00fc0ff03f1
noncomputable def c602tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c3fe3ff80fe3ff43f230f8cfe
noncomputable def c602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c602tl c602tr
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c602t⟩
theorem c602tl_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tl.values = true := by
  decide +kernel
theorem c602tr_closed : every (GhostNGram.checkLocal c602M c602S 1) c602tr.values = true := by
  decide +kernel
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c602tl c602tr (by decide +kernel) c602tl_closed c602tr_closed
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 121589477
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0f0c3f230f8cfe03c40fd00c00fc0ff03fd
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 761589237
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f700fdfcf3000f1c03c433ccccf30c0cc000c3000cf0330f3cc
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff3f3fcc3ff3cffcc0ff3c3fcfc3f2c0fc8c3f20c0f8cff3
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 2) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 2) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 761589277
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fd3ff4ff103f4cfd03c4cf100c0ccc3f303f1
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0fcc3fecff8ffec3f8cfec0f8c3ef0fbcfe
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 761589437
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f7ffc03c43f133f3cfc00c3c30f0f0ffc
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc3fe3ffbffe0fc8c3e0ff4ffdfff4cfe
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 761589457
noncomputable def c607t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83f330fbffd0fc8cfef3f7c3d03f4ffc00c0cfc03c43fd
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  decide +kernel
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 761589477
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03f4cfd0ff40f100c0cfc3ff03f1
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccffefffbcfe30fbc3e33f83fe
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 118877257
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3dc0c40f1c3c70cc00c000c0330031
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0c3c3f4c0230fb0c3
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 119037257
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f100f70cc00c000c0330031
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfc3c30c3c3cf0cc3e000b00230080c3
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 119197257
noncomputable def c611tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f100f70cc00c000c0330031
noncomputable def c611tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0c0c33008c3ec00f0c3
noncomputable def c611t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c611tl c611tr
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c611t⟩
theorem c611tl_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tl.values = true := by
  decide +kernel
theorem c611tr_closed : every (GhostNGram.checkLocal c611M c611S 1) c611tr.values = true := by
  decide +kernel
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c611tl c611tr (by decide +kernel) c611tl_closed c611tr_closed
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 120477257
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc30f0fc3203f4c3230fbc3103c40cc00c000c00c403d
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 120637257
noncomputable def c613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c3c330cbc3230f80f100f40cc00c000c00c40fd
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c613t⟩
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  decide +kernel
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 118557277
noncomputable def c614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c300f8c3e03c403003300fd
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c614t⟩
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  decide +kernel
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 118877357
noncomputable def c615tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c4f310cc7331fcc703130c40cc00c300cc333c31
noncomputable def c615tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0c3c3330fcc3cf0ccc2f308c0203f70fdf008c3e
noncomputable def c615t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c615tl c615tr
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c615t⟩
theorem c615tl_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tl.values = true := by
  decide +kernel
theorem c615tr_closed : every (GhostNGram.checkLocal c615M c615S 1) c615tr.values = true := by
  decide +kernel
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c615tl c615tr (by decide +kernel) c615tl_closed c615tr_closed
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 118877377
noncomputable def c616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c30c08c3e03c403003300fd
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c616t⟩
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  decide +kernel
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 3958557457
noncomputable def c617t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf00f8c3e0f0cc3d00c00fc03c40fd
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c617t⟩
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  decide +kernel
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 5238557457
noncomputable def c618t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0030f0c00f30f40fd00c00fc03c4c3e
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c618t⟩
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  decide +kernel
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 7798557457
noncomputable def c619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3033c0fd30f8f3e03c4c3d00c033003f0f3d
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c619t⟩
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  decide +kernel
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 11638557457
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c43f130f40fc00c00f00fc03fc
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf0c0c3c3033ccfe0ff4ffd30f8ffe
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 15478557457
noncomputable def c621t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e0f0cc3d00c00fc03c40fd
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c621t⟩
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  decide +kernel
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 16758557457
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e0f0cc3d00c00fc03c40fd
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 18038557457
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd30f8c3d03f4cfd03c4cf100c303003f3cf1
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff00c3c330fccff
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 1) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 20598557457
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f43f130f43fc00c03f003f00f1
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3c303fccfe0ff4ffd30f8ffe
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 21878557457
noncomputable def c625t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc3c303fccfe3ff4c3e3ff8cfd30f40fd03c403003f03fc0fc43fd
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c625t⟩
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  decide +kernel
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 24438557457
noncomputable def c626t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3e0f0cc3d00c00fc03c40fd
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c626t⟩
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 1) c626t.values = true := by
  decide +kernel
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 118557477
noncomputable def c627t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f83c303c403003f00fd
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c627t⟩
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  decide +kernel
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 10358557497
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc3e0f0c0fd00c00fc03c403e
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 23158557497
noncomputable def c629t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33fcffe33f83fe0f0cc3e03f43fd03c403003f03fc0fc40fe
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c629t⟩
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  decide +kernel
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part180
