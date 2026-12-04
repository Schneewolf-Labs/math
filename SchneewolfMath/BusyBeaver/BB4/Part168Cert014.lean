import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c954M : Machine 4 := unpackMachine4 20743917217
noncomputable def c954tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x64573854014a000005010000000031404075800685b480000000000c0000050064572800020644d6d21d75800685b48
noncomputable def c954tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x74644d29b85285000006020001400002839d75d1a16dd6101d28019178d4001d1a16dd6101d74685b7585d74a00019e85
noncomputable def c954tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1154932001) c954tll c954tlr
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1d60019149ec021200644d5f75d60000649ec00081915d23b75d74019e60ac001d1917982b758480006851dd6120000141b0000115ce200c014a00019117494200000200dd75d00684a6e208200000200d420800000803612500000200c075d0067982b
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 8096020187758) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 6 0x684645700644644d000180000), (unpackWindows 14 3 6 0x75d74075d00075d75801d61849475848014a494214208208200008000140000), c954t⟩
theorem c954tll_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tll.values = true := by
  decide +kernel
theorem c954tlr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tlr.values = true := by
  decide +kernel
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1154932001) c954tll c954tlr (by decide +kernel) c954tll_closed c954tlr_closed
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 2) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 8096020187758) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 20871917217
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd330c4cf31003c43cf0000c00c300c3c0c031
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f03c0cc03f330fc300ecf00b3f02ccf083c0e
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 2) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 20935917217
noncomputable def c956tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf31300c40c31330c43cf0000c000f00c3c00031
noncomputable def c956tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc00803cd0c008cc0d00fc4000d30034cf0d
noncomputable def c956tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c956tll c956tlr
noncomputable def c956trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3383c0e0c33b33c2cf0083f02cfc08300e
noncomputable def c956trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cfc0c3f330fc003f0c00c3c0303c0cc03f
noncomputable def c956tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3) c956trl c956trr
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15362) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c956t⟩
theorem c956tll_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tll.values = true := by
  decide +kernel
theorem c956tlr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tlr.values = true := by
  decide +kernel
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c956tll c956tlr (by decide +kernel) c956tll_closed c956tlr_closed
theorem c956trl_closed : every (GhostNGram.checkLocal c956M c956S 2) c956trl.values = true := by
  decide +kernel
theorem c956trr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956trr.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 2) c956tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3) c956trl c956trr (by decide +kernel) c956trl_closed c956trr_closed
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 2) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15362) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 20999917217
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc00800f100f340002300c4cc31000c030f00f3c0cf31
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc0f03300fccc3f0c0383c0ecf00b3f02ccf080003
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3074) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 2) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 2) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3074) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 21063917217
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf00800f100f373002300c4cc31000c030f00f3c0cf31
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f03c0cc03f330fc0003ccf08300e0f0380c03
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 2) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 2) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 21191917217
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccc03f03f3730020c038c031003c433f0000c030f00ffc003cd
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 2) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 21575917217
noncomputable def c960tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf1333c400f130cc4cf31303c73cf0300c730f0000c030f00f3c0cc31
noncomputable def c960tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33c02ccc08c3cd3333403cdcc00800cd30334c30d30034cc0d33c340ccd
noncomputable def c960tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c960tll c960tlr
noncomputable def c960trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330cecf3383f0e0cc3b330ecfc3b300e0f03b33c2cc30b3cc20c03b3c0e
noncomputable def c960trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f33cfcc03f0fccf3f33330fc3333ccccf3c33cc0cc3c3300ccc0f33
noncomputable def c960tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c960trl c960trr
noncomputable def c960t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212738) c960tl c960tr
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c960t⟩
theorem c960tll_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tll.values = true := by
  decide +kernel
theorem c960tlr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tlr.values = true := by
  decide +kernel
theorem c960tl_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c960tll c960tlr (by decide +kernel) c960tll_closed c960tlr_closed
theorem c960trl_closed : every (GhostNGram.checkLocal c960M c960S 2) c960trl.values = true := by
  decide +kernel
theorem c960trr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960trr.values = true := by
  decide +kernel
theorem c960tr_closed : every (GhostNGram.checkLocal c960M c960S 2) c960tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c960trl c960trr (by decide +kernel) c960trl_closed c960trr_closed
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 2) c960t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212738) c960tl c960tr (by decide +kernel) c960tl_closed c960tr_closed
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 21639917217
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf33300fc0cc20c0380333003c403cd000c030f0300c73002
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 3 3 2 0x3300), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 2) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 21703917217
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccc03f03ccc0cf300fcc03cdcc008c031000c030f0003c4300e
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 2) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 20487933297
noncomputable def c963t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03f00ff730020c038c031000c030f00c33000f1
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c963t⟩
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 2) c963t.values = true := by
  decide +kernel
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 20487933377
noncomputable def c964tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cccf3c0c0c33330f000c0c3003c0cf0
noncomputable def c964tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f4ff1ffc43f1c0c40f1c3c73f1
noncomputable def c964tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c964tll c964tlr
noncomputable def c964trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc038c020038ffdc3f43fdcff7ffd
noncomputable def c964trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcce00fff0e0c3b30e3c38cce
noncomputable def c964tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c964trl c964trr
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c964t⟩
theorem c964tll_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tll.values = true := by
  decide +kernel
theorem c964tlr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tlr.values = true := by
  decide +kernel
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c964tll c964tlr (by decide +kernel) c964tll_closed c964tlr_closed
theorem c964trl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964trl.values = true := by
  decide +kernel
theorem c964trr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964trr.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c964trl c964trr (by decide +kernel) c964trl_closed c964trr_closed
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 20487933397
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ccc300c730cccc03030cc0f3300cf00f3c030f0000c33030cc3c33cf0
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cfc3cce0c03830ce300fc03fd30ff4c33d00fc4c03d303f73002
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 2) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 20487933497
noncomputable def c966t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0ff30020c038c03f300c400f1000c030f00c3f003fd
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c966t⟩
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 2) c966t.values = true := by
  decide +kernel
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 20487933577
noncomputable def c967tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfcf3c0c3c33f30f000c0c3003c0cf0
noncomputable def c967tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0f7ff100f73f103c70f10fc4ff1
noncomputable def c967tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c967tll c967tlr
noncomputable def c967trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x338c023038ffdc3f43fdcff7ffd
noncomputable def c967trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fffce00ff3ce333bcce0f38fce
noncomputable def c967tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12494) c967trl c967trr
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c967t⟩
theorem c967tll_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tll.values = true := by
  decide +kernel
theorem c967tlr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tlr.values = true := by
  decide +kernel
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c967tll c967tlr (by decide +kernel) c967tll_closed c967tlr_closed
theorem c967trl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967trl.values = true := by
  decide +kernel
theorem c967trr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967trr.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12494) c967trl c967trr (by decide +kernel) c967trl_closed c967trr_closed
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 20487933597
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff1300c400f10fff033fcccff33ffc0c3f03ff0cc0f033f0000c030f003fc330fc
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff00ffcc03f303fcc3ff0cf3b30020c0380ffd00ff4c3fd33ff43fce
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 2) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 2) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 20487941377
noncomputable def c969tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031fc0c730cc3c333f0cc3c3c3f0f0000c030f0cc3c030cc
noncomputable def c969tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff730fd3c3f7f0fd3c0f7f03dc03c4c0f1f03c430fd
noncomputable def c969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c969tll c969tlr
noncomputable def c969trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300e00c3b3002fc008300eccff4f3fd30ff7c3fd0cff7f3fd
noncomputable def c969trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0fcc03ff00fcf03fccc38f30e30c3bc30e0cc3bf30e
noncomputable def c969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197390) c969trl c969trr
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c969t⟩
theorem c969tll_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tll.values = true := by
  decide +kernel
theorem c969tlr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tlr.values = true := by
  decide +kernel
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c969tll c969tlr (by decide +kernel) c969tll_closed c969tlr_closed
theorem c969trl_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trl.values = true := by
  decide +kernel
theorem c969trr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969trr.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 2) c969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197390) c969trl c969trr (by decide +kernel) c969trl_closed c969trr_closed
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 2) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 20487941577
noncomputable def c970tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c0c7f0313c3f3f0fc300c7f0f00c3f330f0000c030f03c3c330fc
noncomputable def c970tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30fdcc3f700fd303f7c0fd3c0f7f03dc03c4303dcc0f400fd
noncomputable def c970tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c970tll c970tlr
noncomputable def c970trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc008300e3cff7f3fdcc00bc3fd0cff703fdfc3f403fd30ff733fd
noncomputable def c970trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03ffc0fff3ce300ffc03f0cf3b33cec0f38c3cef0f38f3ce
noncomputable def c970tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c970trl c970trr
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c970t⟩
theorem c970tll_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tll.values = true := by
  decide +kernel
theorem c970tlr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tlr.values = true := by
  decide +kernel
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c970tll c970tlr (by decide +kernel) c970tll_closed c970tlr_closed
theorem c970trl_closed : every (GhostNGram.checkLocal c970M c970S 2) c970trl.values = true := by
  decide +kernel
theorem c970trr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970trr.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 2) c970tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c970trl c970trr (by decide +kernel) c970trl_closed c970trr_closed
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 2) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 20487949217
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f13fc40f1c3c43f133c3cf000c00f0c3c3031
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcc0e333bcce3ff7ffdc0f43fdcff4c02
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 20487957237
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300fc30ff00ff730020c03803cc300c4000c000c030f00033000f1
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 2) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 20487957437
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fc0c3f0f0fcfc3f0f03c000c3f0300c3c3f03c
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff0c038c03ffc0fc03fd003c4f0fdfc3f73002
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 2) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 2) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 20487957497
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ff30020c038c03f300c400f1000c030f000ff003fd
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 2) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 20487957537
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fd03fc4c0fd300c40ffc33ff000f100ff03ff0303f033f0000c030f003fc0c3fc
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff3fff0cffc30ffcc3ff33ff300fc33ce0ff3b300203ff4cffd0c03b303f
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 2) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 20487973217
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0fd300c400f103fc40ff0000c030f00cfc03ff0
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc33ce0ff3b300230ff40ffd33ff4300e
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 2) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 2) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 20487981217
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc4cf1f3c73f103c7cf0c0c70f000c00f033c30f1
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03f3f38ccef33bfce303bffd300b3fdc3f43fd3ff7c0e
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 20551989217
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ff4ccfd00ff4cf3d300f4c33d303f403f1300c400f100fc000300c3c00cf003fc00ff1
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f300fc033f0ff383cce0cf380f030c0380fc20ff083cc2cc00830c20cf0830ce
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 2) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 2) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 20615989217
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcffd00ff4c3fd303f4c33d33cf4ccfd03fc400f100fc40cf0000c030f0300c4c03d
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfc0f3f03c0c33ce0ff38c03f0c3383fc20c03833c20c3083cc203f083cce
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 2) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 2) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 20679989217
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf03300fc03c203f08300e003c403fd000c030f0300c73002
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 2) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 20743989217
noncomputable def c981tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff1300c400f100fc403f0000c030f0033c00ff0
noncomputable def c981tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30c230ff4cffdcc008ccfd30cf4cf3d303f403fd
noncomputable def c981tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c981tll c981tlr
noncomputable def c981trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf030f33833ce0ff38300e0cf080fc20ff0830ce
noncomputable def c981trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0cff00ffc0f3f03f0cc03f00cfc00ff
noncomputable def c981tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c981trl c981trr
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c981t⟩
theorem c981tll_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tll.values = true := by
  decide +kernel
theorem c981tlr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tlr.values = true := by
  decide +kernel
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c981tll c981tlr (by decide +kernel) c981tll_closed c981tlr_closed
theorem c981trl_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trl.values = true := by
  decide +kernel
theorem c981trr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981trr.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 2) c981tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c981trl c981trr (by decide +kernel) c981trl_closed c981trr_closed
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 2) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 20871989217
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc008cf31003c403fd0f3c0c031000c00c300c3c0cc31
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc0f03300fccc3fcff08300ecfc0b33c203f083c0e
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 2) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 20935989217
noncomputable def c983tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc40c31330c4c331033c03cf0000c000f00c3c0c031
noncomputable def c983tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330200ff73002cf008c33d00fc4c03d330f4cf3d
noncomputable def c983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c983tll c983tlr
noncomputable def c983trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc03b33c203f0b3fc2cc3083cc20fc0b3f020c30b3cc2
noncomputable def c983trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3f330fc033f30cfcc03f0c3383cce03c0c0c3f
noncomputable def c983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c983trl c983trr
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209666) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c983t⟩
theorem c983tll_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tll.values = true := by
  decide +kernel
theorem c983tlr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tlr.values = true := by
  decide +kernel
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c983tll c983tlr (by decide +kernel) c983tll_closed c983tlr_closed
theorem c983trl_closed : every (GhostNGram.checkLocal c983M c983S 2) c983trl.values = true := by
  decide +kernel
theorem c983trr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983trr.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 2) c983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c983trl c983trr (by decide +kernel) c983trl_closed c983trr_closed
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 2) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209666) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 20999989217
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330020300800f100ff40002300c4cc31000c030f00f3c0cf31
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3f33cfc000303c0cc03fcff08300ecfc0b33c203f083c0e
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211970) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 2) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 2) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211970) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 21063989217
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c02cfc0800f100ff73002300c4cc31000c030f00f3c0cf31
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc0f03300fccc3f0f038000303f0b3fc20c0380c03
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 2) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 2) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 21191989217
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf33300fc0fc203ff730020c038c031003c433f0000c030f00ffc003fd
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 2) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 21319989217
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fdcc008c03d30cf4cf3d300c400f1000c030f0033c003f1
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f03cfc3cce03cccc03f0ff08300e0f30833c203f0830ce
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 2) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 2) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 21511989217
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff4c03d30cf4cf3d300c400f1000c030f0033c003f1
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0f3380f33300fc300e0c3083cc203f0830ce
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 2) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 21575989217
noncomputable def c989tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c403f1003c4c0f1033c43cf0cf3c330f0000c030f0033c0c031
noncomputable def c989tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc30b30c230ff4cffdcc008c0fd333f4c33d33fc4c03d33cf403fd
noncomputable def c989tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c989tll c989tlr
noncomputable def c989trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3b3f0ecc038330eccc383fc2cff0b33c2cf30833c203f08300e
noncomputable def c989trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33cfcc03f00cfcc33fccf3b3fcecc3383ccecf3380f33
noncomputable def c989tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c989trl c989trr
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c989t⟩
theorem c989tll_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tll.values = true := by
  decide +kernel
theorem c989tlr_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tlr.values = true := by
  decide +kernel
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c989tll c989tlr (by decide +kernel) c989tll_closed c989tlr_closed
theorem c989trl_closed : every (GhostNGram.checkLocal c989M c989S 2) c989trl.values = true := by
  decide +kernel
theorem c989trr_closed : every (GhostNGram.checkLocal c989M c989S 2) c989trr.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c989trl c989trr (by decide +kernel) c989trl_closed c989trr_closed
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 2) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 21639989217
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cccc03f03f08300e00ccc03fdcc008c031000c030f0003c40cc2
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 2) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 21703989217
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3300fc0cf30c0380f3300fcc03fdcc008c031000c030f0003c40fc2
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 2) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 20615997217
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03fcc008300e03f0c00f1000c030f0300c403fd
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 2) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 20679997217
noncomputable def c993tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31890000a9901580000a040000003281000068dde571bc00d1bc80000000060000280d1bb046300346f237bc00d1bc8
noncomputable def c993tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xac28000302463668df7871bd9a37de1def668df78408900d15ddc6d8001bb177b60006ec54624001bb1408c1a37de1
noncomputable def c993tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3816346880665) c993tll c993tlr
noncomputable def c993trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x37bc0006976def6034597918c0006976c6f0001a5d918d80d165e000a000183808c00d192e001068de4fb1bd80d165e
noncomputable def c993trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xde24001a35c08c00ddc4bc624001a35f7bd80ddc330158001a25d18d80ddc33c6f603770cc0041a2bc4b
noncomputable def c993tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 74380291) c993trl c993trr
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3378662867714) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x346e03440030000), (unpackWindows 13 3 5 0x6f7bc6f68c6f7bc6378463004637896312015800200028000), c993t⟩
theorem c993tll_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tll.values = true := by
  decide +kernel
theorem c993tlr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tlr.values = true := by
  decide +kernel
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3816346880665) c993tll c993tlr (by decide +kernel) c993tll_closed c993tlr_closed
theorem c993trl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trl.values = true := by
  decide +kernel
theorem c993trr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993trr.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 74380291) c993trl c993trr (by decide +kernel) c993trl_closed c993trr_closed
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 2) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3378662867714) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 20743997217
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd33ff403fd03fc4c0fd30ff43ff0300c433f0000c030f003fc000f1
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff303fc03ff30ffc0fc30ff0c3fce0c03833ce0cf0cc03f
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 2) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 20935997217
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff7300230cf4c03d00cf4cf3d003c4033103cc40cf0000c030f0300c403f1
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f03cfc0fc30330c3cc3300fc30ce0f3383fc20f30833c20c03830c3
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 2) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 20999997217
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33002cf00800f100ff40002300c4cc31000c030f00f3c0cf31
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc3f33cfc0c0303f0cc03f0c0383c0ecfc0b33c2cff080003
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3842) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 2) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 2) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3842) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 21063997217
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c02cfc0800f100ff73002300c4cc31000c030f00f3c0cf31
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cfc0fc3300fccc3f0000c0c03cff08300e0f0380f03
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 2) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 21575997217
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xffd303f403fd30ff400f1000c030f0300c40ff1
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300fc0ff30ffcc3fcecc008300e0cf3833f3
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 2) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 21639997217
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff3300fc033303f08300e03ccc03fdcc008c031000c030f0003c40cc2
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 2) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 21703997217
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc03fcc008300e03fcc00f1000c030f0300c403fd
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 21767845217
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fcc02303bc0ec3c4cf100c303103c7cf1
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 23111853217
noncomputable def c1002tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1ccc40f1c3c70f000c033003c3031
noncomputable def c1002tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc2cc34c023c0b00d3fc7ff1003430d
noncomputable def c1002tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1002tll c1002tlr
noncomputable def c1002trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303c338ccef338f0e330bcc230380ce
noncomputable def c1002trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cff03f3c0ff0300fc33f
noncomputable def c1002tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c1002trl c1002trr
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1002t⟩
theorem c1002tll_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tll.values = true := by
  decide +kernel
theorem c1002tlr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tlr.values = true := by
  decide +kernel
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1002tll c1002tlr (by decide +kernel) c1002tll_closed c1002tlr_closed
theorem c1002trl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002trl.values = true := by
  decide +kernel
theorem c1002trr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002trr.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c1002trl c1002trr (by decide +kernel) c1002trl_closed c1002trr_closed
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 23111893217
noncomputable def c1003tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf0300c43330cccc000f00f0c33c30000c03030cc0c00330
noncomputable def c1003tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcd30334c00d33034c30d033c4ccf130cc400f1303c403f1
noncomputable def c1003tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c1003tll c1003tlr
noncomputable def c1003trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ecc0380cc20f30b3cc2ccc0830c2333373002cf00b30c2
noncomputable def c1003trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfcc03f330fc033f0c3383ccecf038330eccc380303
noncomputable def c1003tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1003trl c1003trr
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1003t⟩
theorem c1003tll_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tll.values = true := by
  decide +kernel
theorem c1003tlr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tlr.values = true := by
  decide +kernel
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c1003tll c1003tlr (by decide +kernel) c1003tll_closed c1003tlr_closed
theorem c1003trl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trl.values = true := by
  decide +kernel
theorem c1003trr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003trr.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1003trl c1003trr (by decide +kernel) c1003trl_closed c1003trr_closed
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 23111973217
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd300f4c33d00fc4c031003c40ff103fc03cf00cfc030f0000c000f0033c03ff0
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f00c0cc03f0cf3830ce0f3383fce0330b30020c3080ffd00ff4c3fd33ff4300e
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 23175845217
noncomputable def c1005tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c23008f0203080f100c3031ccc70f1
noncomputable def c1005tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff3033038f0e0c0cf03
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1005t⟩
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tl.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tr.values = true := by
  decide +kernel
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 23239845217
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c23008f0203080f100c3031ccc70f1
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x333f00ff03f0cff3033038f0e0c0cf03
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 23303845217
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3308f02030b0c203c70f100c3031ccc4c02
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33f3c0c0c33c38303cc0f0c3
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 23431845217
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc30b3002cf00b3302330c4c331000c00c30300c400f1
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cfcc03f330fc033f0c0383c0e033083cc2cf3080303
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 23495845217
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30830c2cf0083302ccc08c331003c40c31000c0c031330c73002
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f30cfcc03f030fccc3f0c0383c0e033083cc2cf3080303
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 2) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 23559845217
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc308cc23c0b00230080c2c3c733103c703100c00310cc4002
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33fccfc03fcc0cf03c0ff003300cf0ec038c0e000c303
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 23623845217
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcc23038f02030b0c203c70f100c3031ccc4c02
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33f0c0f303000f003300cf03
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 23751877217
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330020c30800f100f340fcd0cfc03ff0000c030f00f3c0c031
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03ffc033f003fc0cff00ccc0f3300f080fc20c038c03f
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 23751893217
noncomputable def c1013tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031330c430f0cccc00f300f3c33c3000cc33030000c030300f0c03330
noncomputable def c1013tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cd03334cf0d33034c30d00334ccf130fc4c0f133cc400f1033c4c00d
noncomputable def c1013tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49969) c1013tll c1013tlr
noncomputable def c1013trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300ecc03b3cc2033083cc2ccf0b3f020c30b3c0200f373002ccc0b30c2
noncomputable def c1013trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33f33cfccc3f00cccc03f00cff3f0ecc33b330ecf038330e0fc3b3cce
noncomputable def c1013tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c1013trl c1013trr
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c1013t⟩
theorem c1013tll_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tll.values = true := by
  decide +kernel
theorem c1013tlr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tlr.values = true := by
  decide +kernel
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49969) c1013tll c1013tlr (by decide +kernel) c1013tll_closed c1013tlr_closed
theorem c1013trl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trl.values = true := by
  decide +kernel
theorem c1013trr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013trr.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c1013trl c1013trr (by decide +kernel) c1013trl_closed c1013trr_closed
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 23751973217
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333f403fd003c40ff1303f40ff00ffc03cf0000c030f00cfc0c031
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f00cfc33ce0ff3803330c3080cc203ff4cffdcc008300e
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 2) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 23815853217
noncomputable def c1015tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c703100c033003c3331
noncomputable def c1015tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c23008f02030830dcfc400dc03730d
noncomputable def c1015tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1015tll c1015tlr
noncomputable def c1015trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cce033b0ce3338f0ef308c0ef03bf0e
noncomputable def c1015trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfc03fccccf33fccf03f
noncomputable def c1015tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c1015trl c1015trr
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1015t⟩
theorem c1015tll_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tll.values = true := by
  decide +kernel
theorem c1015tlr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tlr.values = true := by
  decide +kernel
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1015tll c1015tlr (by decide +kernel) c1015tll_closed c1015tlr_closed
theorem c1015trl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015trl.values = true := by
  decide +kernel
theorem c1015trr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015trr.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c1015trl c1015trr (by decide +kernel) c1015trl_closed c1015trr_closed
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 23815893217
noncomputable def c1016tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x391e00cd8d9e478db3632531e00cd8d9e478033632400c49b6d35003166db4d791e364d8c90012db362640005b55281e478000226405500002810000000060000036daae00000000ca0400c19b6d35
noncomputable def c1016tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x23c899b2e36000ad936caa3c88006e360000db3709800036cd302000a000143800280cdb2a2a8a0000c0805549b67e9015566d9fa791e36cd8d9e478d93636531e36cd8d9015466d9fa63c88000302
noncomputable def c1016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1313780062425) c1016tll c1016tlr
noncomputable def c1016trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x23c8b6cdb728f220336dc8098b6cdb722a9edb36568aa780cd95a2a9ed93656809880cdb728f2366db8da3c8c9b6e36026366db8da3c899b6e368f2366cb8d809899b6e36026326db8d8002b6da556
noncomputable def c1016trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c7966d9b1f91e59b66c7e47866d9b1c00499b66c74c7866d9b1c004d9b66c74c780019b1c05549b26bf015566c9afc00049b669701540019a5c00019b6697015466c9aff91e00066c7
noncomputable def c1016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94004355) c1016trl c1016trr
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2459080273462) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6db566da4db19b6b36526c8cd936cd6c9a03340030000), (unpackWindows 8 3 5 0xe47898f23c88131015400240028000), c1016t⟩
theorem c1016tll_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tll.values = true := by
  decide +kernel
theorem c1016tlr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tlr.values = true := by
  decide +kernel
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1313780062425) c1016tll c1016tlr (by decide +kernel) c1016tll_closed c1016tlr_closed
theorem c1016trl_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trl.values = true := by
  decide +kernel
theorem c1016trr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016trr.values = true := by
  decide +kernel
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94004355) c1016trl c1016trr (by decide +kernel) c1016trl_closed c1016trr_closed
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 2) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2459080273462) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 23815973217
noncomputable def c1017tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x168d5a5793e00009990001568ca040005b75281000158d5a540003edbae001540000a04002c6b1aa80000000060000046ad180000afb46aa00000003281
noncomputable def c1017tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a8a0000c0a7c98000302e4f8fb3e76405519f68ed015567da3b533e00cf9d9e4f8033e76400c19f6dbd015558d62d40555a358b5003167db6f533e3ecf9d9
noncomputable def c1017tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1273821593) c1017tll c1017tlr
noncomputable def c1017trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x266033edca7c980cfb72026767db8fa7c9d9f6e3e000afb6d55a7c98006e3e026667db8f80003ecfc26000a0001438002c6ad50e000a033ecaa7c999f6e3e
noncomputable def c1017trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x4cf967d9f3f93e59f67cf4cf867d9f3f93e19f67cf001367d9f3d33e00067cfe4f80019f3c05500067979f26fb3edc800059e6483000067d9e5c00499f67cf
noncomputable def c1017tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41270705010) c1017trl c1017trr
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 65860354) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7db767d8cfb5a35ac6afb46358becf019f1ab40030000), (unpackWindows 8 3 5 0xe4f899f27c98133015400240028000), c1017t⟩
theorem c1017tll_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017tll.values = true := by
  decide +kernel
theorem c1017tlr_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017tlr.values = true := by
  decide +kernel
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1273821593) c1017tll c1017tlr (by decide +kernel) c1017tll_closed c1017tlr_closed
theorem c1017trl_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017trl.values = true := by
  decide +kernel
theorem c1017trr_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017trr.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41270705010) c1017trl c1017trr (by decide +kernel) c1017trl_closed c1017trr_closed
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 65860354) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 23879845217
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03f00cfc3cc20c0380333cc00830c2000c0c031003c40cc2
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 23943853217
noncomputable def c1019tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc703100c033003c3331
noncomputable def c1019tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc2030b0c23308c02c03430dcc34f02
noncomputable def c1019tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c1019tll c1019tlr
noncomputable def c1019trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333ccccce3c380cec33bcce
noncomputable def c1019trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cffc3ff3cc03fc0fc33f
noncomputable def c1019tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c1019trl c1019trr
noncomputable def c1019t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1019tl c1019tr
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c1019t⟩
theorem c1019tll_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tll.values = true := by
  decide +kernel
theorem c1019tlr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tlr.values = true := by
  decide +kernel
theorem c1019tl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c1019tll c1019tlr (by decide +kernel) c1019tll_closed c1019tlr_closed
theorem c1019trl_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019trl.values = true := by
  decide +kernel
theorem c1019trr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019trr.values = true := by
  decide +kernel
theorem c1019tr_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c1019trl c1019trr (by decide +kernel) c1019trl_closed c1019trr_closed
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1019tl c1019tr (by decide +kernel) c1019tl_closed c1019tr_closed
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 23943893217
noncomputable def c1020tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30cc400f1cccc0c031330c73c3000cc33030000c030300f0c03330
noncomputable def c1020tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf00b330203334cccdcc008c30d00334c00d033c4ccf133034c0cd
noncomputable def c1020tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c1020tll c1020tlr
noncomputable def c1020trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc33b30cecf038330eccc38300ecc0383cc2cc3080cc2cf3083c0e
noncomputable def c1020trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc33f3ccfccc3f3f0fc033f0f3ccc03fcf33803330c3ccf03f
noncomputable def c1020tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15566) c1020trl c1020trr
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c1020t⟩
theorem c1020tll_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tll.values = true := by
  decide +kernel
theorem c1020tlr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tlr.values = true := by
  decide +kernel
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c1020tll c1020tlr (by decide +kernel) c1020tll_closed c1020tlr_closed
theorem c1020trl_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020trl.values = true := by
  decide +kernel
theorem c1020trr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020trr.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15566) c1020trl c1020trr (by decide +kernel) c1020trl_closed c1020trr_closed
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 2) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 23943973217
noncomputable def c1021tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3ff403fd30ff4c0fd300f4c33d333f400f10ffc0c0310cfc000300c3c03cf003fc00ff1
noncomputable def c1021tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf33f3c0fc033f0f3cc03330c3ccc03f0cf3830ce0f3380cc2cc00830c20c0383fce
noncomputable def c1021t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1021tl c1021tr
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c1021t⟩
theorem c1021tl_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021tl.values = true := by
  decide +kernel
theorem c1021tr_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021tr.values = true := by
  decide +kernel
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 2) c1021t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1021tl c1021tr (by decide +kernel) c1021tl_closed c1021tr_closed
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
