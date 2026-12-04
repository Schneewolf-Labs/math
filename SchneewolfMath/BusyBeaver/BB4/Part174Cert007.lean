import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part174
noncomputable def c692M : Machine 4 := unpackMachine4 17373573217
noncomputable def c692tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c43ff0cffc333f0000c330300cfc00ff0
noncomputable def c692tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0b30c20cf083002303f40ffd33ff73002
noncomputable def c692tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c692tll c692tlr
noncomputable def c692trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3b33ce0ff3b30cecff08300ecc03833ce
noncomputable def c692trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc0ff30ffc0f3f000fcc03f30cfccf3f
noncomputable def c692tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c692trl c692trr
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c692t⟩
theorem c692tll_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tll.values = true := by
  decide +kernel
theorem c692tlr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tlr.values = true := by
  decide +kernel
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c692tll c692tlr (by decide +kernel) c692tll_closed c692tlr_closed
theorem c692trl_closed : every (GhostNGram.checkLocal c692M c692S 2) c692trl.values = true := by
  decide +kernel
theorem c692trr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692trr.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 2) c692tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c692trl c692trr (by decide +kernel) c692trl_closed c692trr_closed
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 2) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 17373581217
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30fd3008ff1ffc40fdc3c43f100c0c3003c73f1
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3ffcff03f0cff33ff33b033f308c0e333803f
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 1) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 17373589217
noncomputable def c694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3ff03f03ff0333f08c0e00fc3c2c3f4c02c3c403030c00f103f73c2
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c694t⟩
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  decide +kernel
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 17693469217
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cc20c30b30c20c00803cd30f373002003c43cf0cf3c330f0000c030f0033c003f1
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcc33f000fc033330cccc03f0f3380ccec333b00ce0c03800ce0c338c033
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 2) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 2) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 17693493217
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc3cf3f3c0ccc0e3c3b33330080f10f34cf000c03303fc0f02
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 17693509217
noncomputable def c697tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3400f103fc403cd03fc03ff0000c030f0cc3c33ff0
noncomputable def c697tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0b30c20cf0b33c203c083f0233f343002cc00b3f02
noncomputable def c697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c697tll c697tlr
noncomputable def c697trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fcf3fce300cc03f30cf3b33ce0c03b300ecc3383fce
noncomputable def c697trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff33cfcc0ff30ffcc33f33fcc003f300fc0f3f
noncomputable def c697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c697trl c697trr
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212930) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c697t⟩
theorem c697tll_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tll.values = true := by
  decide +kernel
theorem c697tlr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tlr.values = true := by
  decide +kernel
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c697tll c697tlr (by decide +kernel) c697tll_closed c697tlr_closed
theorem c697trl_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trl.values = true := by
  decide +kernel
theorem c697trr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697trr.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 2) c697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c697trl c697trr (by decide +kernel) c697trl_closed c697trr_closed
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 2) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212930) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 17693573217
noncomputable def c698tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc73ff0003c40ff0000c030f0cc3c03ff0
noncomputable def c698tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccf0b30c20cf08300230ff40ffd33ff73002
noncomputable def c698tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c698tll c698tlr
noncomputable def c698trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff3b33ce0ff3b30cecff08300ecc03833ce
noncomputable def c698trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc0ff30ffc0f3f000fcc03f30cfccf3f
noncomputable def c698tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c698trl c698trr
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c698t⟩
theorem c698tll_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tll.values = true := by
  decide +kernel
theorem c698tlr_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tlr.values = true := by
  decide +kernel
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c698tll c698tlr (by decide +kernel) c698tll_closed c698tlr_closed
theorem c698trl_closed : every (GhostNGram.checkLocal c698M c698S 2) c698trl.values = true := by
  decide +kernel
theorem c698trr_closed : every (GhostNGram.checkLocal c698M c698S 2) c698trr.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 2) c698tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c698trl c698trr (by decide +kernel) c698trl_closed c698trr_closed
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 2) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 17693589217
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f08c0233083c2c3c43fd00c0cf003c73fd
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcfff33f03ff0ff00ff03f3338fcec0cc33f
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 16670573577
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f33c8c0e33380f1333703c00c3c30f0f0c32
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 17886589217
noncomputable def c701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fcc0e30cc03f3334c3200c3c3003c700e
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c701t⟩
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  decide +kernel
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 16670613377
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfcc3cf0ffc033000c0c30f0c0f30
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3cc8c0e3c380320334ccd3f34c32
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 16670621217
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3038f0e30c8ccd3f34f3203c7ff000c7f3000c3c30f3c030d
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 16734629217
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf0e000cc0e30c8f320c38ccdffc00f1fcc0030f0c0330f3c0fcd
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 16862629217
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10337cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc0e0c38f0e30c83320f34fcd00c8f32
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 16926629217
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3000fc030e0300c03030c3343032000c0f030003c4300e
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 2) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 17054629217
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c380033038c323cc830e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 17118629217
noncomputable def c708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf0e000cc0e30c8f320c38ccd00c40f1f3c0030f0c3f30ffc0fcd
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c708t⟩
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  decide +kernel
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 17182629217
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10337cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300fcc0e0c38f0e30c83320f34fcd00c8f32
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 17246629217
noncomputable def c710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c380033038c323cc830e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c710t⟩
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  decide +kernel
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 17374629217
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10337cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc30e3c380330cc8f320f34fcd30c8c0e
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 17502629217
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c380333038c323cc830e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 17758629217
noncomputable def c713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3c380333038c323cc830e3337ff003c7f3000c3c30f3c0fcd
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c713t⟩
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  decide +kernel
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 17886629217
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f340f13337cf000c3c30fcc3ff0
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f30fccf0e3cc8c0e0c38033
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 16670637237
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbcf13337ccdf0300f100c3030f0c0cf1
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff03803f33cbcf23038c3f
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 16670637257
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf33703100c3c30f0300f1
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cff03ff3c8c0e00fc33f
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 16670637337
noncomputable def c717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f30c8cf2303bc0c03c400c00c3c303030ccd
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c717t⟩
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  decide +kernel
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 16670637357
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcc3233c8c0e03c4c0d00c3c30f030ccd
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 16670637377
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccf2303803f03c4ccd00c3c30f030c32
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 16670637397
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cbccd30c80f100c3c30f030ccd
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff3c8c0e00ffc3f
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 1) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 16670637437
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f00ffcf2303833f30c8ccdf337c3c00c3c3003c4cf2
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 16670637457
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc0e33cbcf200fcc323337ccdf0c4030f0c3c3c03c7c32
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 16670637477
noncomputable def c723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f3038cf2f3c803f30c8ccdf337c3c00c3c3003c7c32
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c723t⟩
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  decide +kernel
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 16670637537
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3338fce00fcff23334c3233c8c0e
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 16670637557
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccf2303803f03c4ccd00c3c30f0f0c32
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 16670637577
noncomputable def c726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfccf23038cce03c4ccd00c3c30f0f0c32
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c726t⟩
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  decide +kernel
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 16670637597
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8c32f0c8cf203c4ccd00c3c30f0f3ccd
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff3cfff3f33ffc3ff03803f30fc33f
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 16670653377
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3230380f100c3c30f030cfd
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 16670653577
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfccf23038cce03c4cfd00c3c30f0f0c32
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 16670693297
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff30c8c0e00fc0f100c3c300f30cfd
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 16670693377
noncomputable def c731tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff300f1f333c0cfc303cc3fc3cf00fc3f3000c3c3033c3ff0
noncomputable def c731tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3338c0e3c38fce33c83323cc8ffd33f43fd30c8ff2
noncomputable def c731t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c731tl c731tr
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731tl_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tl.values = true := by
  decide +kernel
theorem c731tr_closed : every (GhostNGram.checkLocal c731M c731S 1) c731tr.values = true := by
  decide +kernel
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c731tl c731tr (by decide +kernel) c731tl_closed c731tr_closed
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 16670693497
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40f133f4ffc00c3c300ff3ffc
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fc03ff0c8c0ef038c3f
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 16670701297
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff7c3fdfffc430fdcc3f400f103fc4f0cc000c0f030fc330fff1
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcfc003ff00fc0f3f0c03833cecc0c833f2fcfcbf3ce
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 2) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 2) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 16670701377
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc4cfdf333fcc03c7ff0f033f3000c3c30f3c3f0c
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcf0e3338fce33c8ff23ff4c323cc8c0e
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 1) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 16670701497
noncomputable def c735tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xcc56000ee75f988077dad0000000ca040000efb2810000dbeca063dc80038dc03f37db63700fc8000180000000006022b3800018003f2000e3723dcdf6d8dc
noncomputable def c735tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f98edb7df5ee63b6df7d40078003be5001f7db6f9731edf6dbe58f723bedb140fcb6fb6c5000001df6f40006db7dbd03f23bedb163dcb6fb6c5
noncomputable def c735tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4095386025389) c735tll c735tlr
noncomputable def c735trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x331aedb796e7e62000163c002807796ecc6a01de5b8002edb796ecc7a01df328007edb7cca000a00010380078000ca2001e01df32b31eedb7cca
noncomputable def c735trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f98b6f2ed7ee62dbcbb5fb98b6fbab77e623bcbb5fb988ef2ed77e623beeadfb988efbab700000021e5c0000ef27970000dbc9e5df98b6fbab7
noncomputable def c735tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4095385535887) c735trl c735trr
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3510464676738) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xdbec77dedb700ef7db40018000), (unpackWindows 8 3 5 0xcc7b1ee40fcf7317e62003f3158000), c735t⟩
theorem c735tll_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tll.values = true := by
  decide +kernel
theorem c735tlr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tlr.values = true := by
  decide +kernel
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4095386025389) c735tll c735tlr (by decide +kernel) c735tll_closed c735tlr_closed
theorem c735trl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735trl.values = true := by
  decide +kernel
theorem c735trr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735trr.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4095385535887) c735trl c735trr (by decide +kernel) c735trl_closed c735trr_closed
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 2) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3510464676738) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 16670701577
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f10fc7cfc00c3c30f0f3ffc
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcfce00fcc0e30c8cf23fc8cce
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 16926709217
noncomputable def c737t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f003fc03ce03c0c03c30c3f43032000c0f030003c4300e
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c737t⟩
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 2) c737t.values = true := by
  decide +kernel
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 17054709217
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f383033038c323cc8f0e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 17118709217
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3ce0c0cc0e30c8f323c38cfd00c40f1f3c0030f0c3f30ffc0ffd
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 17246709217
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0030c0cf0e3cc8c0e0f38ffd03c4cfdf3c0030f0c3f30ffc0c32
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 17758709217
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f383333038c323cc8f0e33f7ff003c7f3000c3c30f3c0ffd
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 17886709217
noncomputable def c742tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff40f133f7cf000c3c30fcc3ff0
noncomputable def c742tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f30fcc3ce3cc8c0e3c38333
noncomputable def c742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c742tl c742tr
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c742t⟩
theorem c742tl_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tl.values = true := by
  decide +kernel
theorem c742tr_closed : every (GhostNGram.checkLocal c742M c742S 1) c742tr.values = true := by
  decide +kernel
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c742tl c742tr (by decide +kernel) c742tl_closed c742tr_closed
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 16670717237
noncomputable def c743tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2f3c8c3233f7cfdf0c80f133c7c3000c3030f033cf1
noncomputable def c743tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3cfff3f0ffcc3ff0ffccef038cce00fc33f
noncomputable def c743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c743tl c743tr
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c743t⟩
theorem c743tl_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tl.values = true := by
  decide +kernel
theorem c743tr_closed : every (GhostNGram.checkLocal c743M c743S 1) c743tr.values = true := by
  decide +kernel
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c743tl c743tr (by decide +kernel) c743tl_closed c743tr_closed
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 16670717257
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c8c0ef3f4c3233c80f1c3c7c0c00c3c30c0c4cfd
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffff3f0fff3ff0cff33ff33803fc0fcf3f
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 16670717337
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfc3ff3338cf2303803f33f7c0c03c400c00c3c303030c32
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 16670717357
noncomputable def c746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00fcc0e333833f30c8c3d33f7c0c00c3c3003c4cf2
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c746t⟩
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  decide +kernel
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 16670717377
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc3ff3038cce00fccfd30cbc0c00c3c3003c4cf2
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 16670717397
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf23038c32f0c8cf203c4cfd00c3c30f033cfd
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3f0ffcffff0fc33ff33803f30fcf3f
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 16670717437
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf2f3f4c3233c80f100c3c30f0f0cfd
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffcfc3ff3ffc33f333bcce00fcf3f
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 16670717457
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbcfd30cbc32f0c40f100c3c30f0f0cfd
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3f0ffcfff00fc33f3038ccef338f3f
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 16670717477
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c8c32f0c8cf203c4cfd00c3c30f0f3cfd
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffcfc3ff3ffc33f333bcce00fcf3f
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 16670717537
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c43fc3ff3ffcf0f0cfc00c3c300fc3cfc
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcfce00fc33f3fc8c0e33f4c3233c8cce
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 16670717557
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc3ff3038cce00fccfd30cbc3c00c3c3003c4cf2
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 16670717577
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcfc3ff3038cce00fccfd30cbc3c00c3c3003c4cf2
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 16670717597
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303bc0ef0c8cf2f3c8cfdf3f7c3c00c3c3003c4c32
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc33f3cfcc3ff33803ff0fff3f
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 17055045337
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0ef00c0f100c000c3030c32
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 17055045377
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3038003f00cc3200c0c0c03c400e
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 17055045397
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f303bc0303c40303030c32
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 17055045537
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cbc3233c83f1fff00f130c83fc33f3cfcf0f00300fc0c3c03f0ffc
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33f30ffc3f3cffc033f3bfce333bff2303bc0ef33803f
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 1) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 17055045577
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30c03f0c0c0cef00ff033038c323cc8f3c00c0c3c03c4f0e
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 17055045597
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0300fcc3200c0c3c03c4c0e
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 17375101217
noncomputable def c762tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0d0cc340031fcfc3fff0003c7ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c762tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33000fcfc330f038f0333cccc30320f0c8f3cd3c334fccd3ff34300e
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16141) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c762t⟩
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tl.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tr.values = true := by
  decide +kernel
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 2) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16141) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 17375117217
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfc03f303bc33f0fccf230cbc323334030f0c00f1f337cf2
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 17375181217
noncomputable def c764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2f3c8ff2f0cbffd30c8cf20ff4cfdf3f40f100c3c300fc4ffd
noncomputable def c764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f00fffcef0cfccef038cce3f38c3f
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c764t⟩
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  decide +kernel
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 17375189217
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3038ff2ffcbcf2f0c8cf20fc83fd33f7cfd3fc0030f0c0cf003c4c32
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3f0cfcf3f33fcc3f0ccc03fff3bcce0f38fcef0cfc3f
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 17375197217
noncomputable def c766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303bc3233cbcf233f7cfd00c3c3003c4c32
noncomputable def c766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffff3f0ffcffff0fc33ff33bc3300fcf3f
noncomputable def c766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c766tl c766tr
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c766t⟩
theorem c766tl_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tl.values = true := by
  decide +kernel
theorem c766tr_closed : every (GhostNGram.checkLocal c766M c766S 1) c766tr.values = true := by
  decide +kernel
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c766tl c766tr (by decide +kernel) c766tl_closed c766tr_closed
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 17695045277
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c83f130cbc323333ccc00c00f003300f1
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff0cc03ff0fc033c038c0e3338c33
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 1) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 17695045337
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffcc03ffcccf0ef0cfcf33cc80f130c8ccc00c030c3f30c0e
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 17695045377
noncomputable def c769tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32ff300f10fc7ccc00c00f03330fcc
noncomputable def c769tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30effc8c0ef03bcf23ccbf3233c8ff2
noncomputable def c769tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c769tll c769tlr
noncomputable def c769trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf300cfc33fcccfcefc38ccef33bfce
noncomputable def c769trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33f00fcc3ff0fcf3f
noncomputable def c769tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c769trl c769trr
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c769t⟩
theorem c769tll_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tll.values = true := by
  decide +kernel
theorem c769tlr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tlr.values = true := by
  decide +kernel
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c769tll c769tlr (by decide +kernel) c769tll_closed c769tlr_closed
theorem c769trl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769trl.values = true := by
  decide +kernel
theorem c769trr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769trr.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c769trl c769trr (by decide +kernel) c769trl_closed c769trr_closed
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 17695045397
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f00fcc0ef0cfc3f33c8c32f0cbccc00c0ccc03c7cf2
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 17695045537
noncomputable def c771tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff2f3c8ff2f0c83f130c8cf2fff03fc3ff0cfc00c03f0f3f00f1
noncomputable def c771tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff3cffc3f0cfff3f00fffcef0cfccef038cce3f38c3f
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c771t⟩
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tl.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 1) c771tr.values = true := by
  decide +kernel
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 17695045577
noncomputable def c772tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32fff00f10fc7cfc00c00f033f0ffc
noncomputable def c772tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0effc8c0ef03bcf23ccbf3233c8ff2
noncomputable def c772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c772tll c772tlr
noncomputable def c772trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cc333fcccfce333bcce0f3bfce
noncomputable def c772trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3fc33f00fcc3ff0fcf3f
noncomputable def c772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c772trl c772trr
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c772t⟩
theorem c772tll_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tll.values = true := by
  decide +kernel
theorem c772tlr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tlr.values = true := by
  decide +kernel
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c772tll c772tlr (by decide +kernel) c772tll_closed c772tlr_closed
theorem c772trl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772trl.values = true := by
  decide +kernel
theorem c772trr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772trr.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c772trl c772trr (by decide +kernel) c772trl_closed c772trr_closed
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 17695045597
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3338cf2f3c8c0e03c4c3200c0cfcf3f3c32
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffcfc3ff3ffc33ff0cc03ff0fcf3f
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 16671437437
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcfc03f0cfcf3f33cbcf23337ccd30c8c0e
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 16671517437
noncomputable def c775tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f7ffc0ff0ffc03c40fc33f0c3c00c3c30f0f3cfc
noncomputable def c775tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff3cfff3f0fffcce00fcc0e33cbcf2333833f
noncomputable def c775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c775tl c775tr
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c775t⟩
theorem c775tl_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tl.values = true := by
  decide +kernel
theorem c775tr_closed : every (GhostNGram.checkLocal c775M c775S 1) c775tr.values = true := by
  decide +kernel
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c775tl c775tr (by decide +kernel) c775tl_closed c775tr_closed
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 18077765277
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c700c00c30300033031
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f00ff03f30fcc033008c0ef03bc03
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 18077765377
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003000fc3002cc008300e300c400f1000c0000c300300002
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 2) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 18077765557
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c70f133c703100c003cc0f00f1
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ff03f30ffc03303bc0e300c03f
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 18077765577
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3080cc2cc0080cf1333c430c2003c4c33c300c4c03c000c0033000cf0c0f1
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3f330fc003f0cc0f3303300ff330e0c00f300ecf308300e0cc3b3003
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 2) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 2) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 18077973217
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x334c0cd333c4c0f1033c4c00d300c43330cccc33030000c0303000cc000f1
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fccc3f000fc3303ccc0cc03f0c00c330eccc38300e333373002cc03b3003
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 2) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 18078053217
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fd00ff400f103fc4c03d03fc03ff0000c030f00cfc0c031
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03cfc30030cf0c3fc30c03833ce03ff4cffdcc0083fce
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 18078621217
noncomputable def c782tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x58bdef7c86de2000df20058806f7c8016237bdf20058bdf27a8000000006028538000180016237c9ea0058c9f27a8
noncomputable def c782tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x127c94540da00725150000f7c94540003e4a2810162f93df200da00002810000000ca040004958281
noncomputable def c782tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23834064840) c782tll c782tlr
noncomputable def c782trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a37c9574002be4f945001a392af44002bdef9450000f92b0d40db806f945000a37be514002c9ef945
noncomputable def c782trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1a000288c002be4a8e200000021a5c002bdf28aa000a00010380db80728aa000a37ca2a8002c9f28aa
noncomputable def c782tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1873276830594) c782trl c782trr
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1873276844317) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x93e4f7c86f900727c9f27bdef78def00def9280018000), (unpackWindows 6 3 5 0xdb81b4001ada140028000), c782t⟩
theorem c782tll_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tll.values = true := by
  decide +kernel
theorem c782tlr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tlr.values = true := by
  decide +kernel
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23834064840) c782tll c782tlr (by decide +kernel) c782tll_closed c782tlr_closed
theorem c782trl_closed : every (GhostNGram.checkLocal c782M c782S 2) c782trl.values = true := by
  decide +kernel
theorem c782trr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782trr.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 2) c782tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1873276830594) c782trl c782trr (by decide +kernel) c782trl_closed c782trr_closed
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 2) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1873276844317) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 18078637217
noncomputable def c783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x333fc0fc33f330cc0e300c03f33370f1c03703100c3c3003c4c32
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c783t⟩
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  decide +kernel
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 18078701217
noncomputable def c784tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f100c3c30c0c4cf1
noncomputable def c784tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32cff4ffdfff7cfdc0f70fd33f43fd
noncomputable def c784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c784tll c784tlr
noncomputable def c784trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3300fc03330cfcef038ccef33bfce
noncomputable def c784trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3f0cff33f3cfcc3fff0c03fc0ffc3f
noncomputable def c784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4035) c784trl c784trr
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c784t⟩
theorem c784tll_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tll.values = true := by
  decide +kernel
theorem c784tlr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tlr.values = true := by
  decide +kernel
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c784tll c784tlr (by decide +kernel) c784tll_closed c784tlr_closed
theorem c784trl_closed : every (GhostNGram.checkLocal c784M c784S 1) c784trl.values = true := by
  decide +kernel
theorem c784trr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784trr.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 1) c784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4035) c784trl c784trr (by decide +kernel) c784trl_closed c784trr_closed
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 18078717217
noncomputable def c785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300fcfd30c8c0e03c70f100c3c30c0c4cfd
noncomputable def c785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffccff00ff03ff0ffcff
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15363) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c785t⟩
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  decide +kernel
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  decide +kernel
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15363) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 18079365397
noncomputable def c786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fcc0cc030c0cf0330c80f1c3c70cc00c00ccc0c4c0e
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c786t⟩
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  decide +kernel
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 18079573217
noncomputable def c787tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3334cccd033c4ccf130334c031003c43330000c00330cccc0c0f1
noncomputable def c787tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fccc3fccc0c003f300fc3003cc00c330e0c03b300eccc383303
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c787t⟩
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tl.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tr.values = true := by
  decide +kernel
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 2) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 18079653217
noncomputable def c788tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40ff1303f4c3fd0ffc0c031000c033f003fc000f1
noncomputable def c788tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0cf0c3fc3000fc3fcecc0c8300e0cf383003
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c788t⟩
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tl.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tr.values = true := by
  decide +kernel
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 2) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 18079685217
noncomputable def c789t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03fcc0cc030c0cf030338c3230380f100c3031c3c70ce
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c789t⟩
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  decide +kernel
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 18141813217
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0c03f3c3b0c23038c03c0080f1033433000c0c303cc3302
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 18141829217
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0c03f3c3b0c23038c030c080cdc008f3000c0c3003c7302
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 18141893217
noncomputable def c792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0b00ec00b302c3080f10fc4f3000c0c300fc00fd
noncomputable def c792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3c0ccc33f0f3ce3f3b0cecc38f0e3338c03
noncomputable def c792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c792tl c792tr
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c792t⟩
theorem c792tl_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tl.values = true := by
  decide +kernel
theorem c792tr_closed : every (GhostNGram.checkLocal c792M c792S 1) c792tr.values = true := by
  decide +kernel
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c792tl c792tr (by decide +kernel) c792tl_closed c792tr_closed
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 18141909217
noncomputable def c793t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc033c0cc0e0f0b3c23c3b30203f70023cc003030c033003c70c2
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c793t⟩
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  decide +kernel
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 18142629217
noncomputable def c794tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3400f13033433f0000c330303c3c03ff0
noncomputable def c794tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc30030300c300e300c8333203cc80f0e
noncomputable def c794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c794tl c794tr
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c794t⟩
theorem c794tl_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tl.values = true := by
  decide +kernel
theorem c794tr_closed : every (GhostNGram.checkLocal c794M c794S 2) c794tr.values = true := by
  decide +kernel
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 2) c794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c794tl c794tr (by decide +kernel) c794tl_closed c794tr_closed
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 18142701217
noncomputable def c795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0cb00effc40fdc3f43f1cfc40f100c0c30c3c4ff1
noncomputable def c795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfff3fc0fc33fccfccc3f30cc03333bccef00c03f
noncomputable def c795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c795tl c795tr
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c795t⟩
theorem c795tl_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tl.values = true := by
  decide +kernel
theorem c795tr_closed : every (GhostNGram.checkLocal c795M c795S 1) c795tr.values = true := by
  decide +kernel
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c795tl c795tr (by decide +kernel) c795tl_closed c795tr_closed
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 18143413217
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f300cf03303b0f2cfc8f0ec0c80f10f34cf000c03303fc3332
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 18143429217
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f2c03b332c0c8332c3c80f10fc4cf000c00f03fc03cd
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc33f3c0ccc33f0f3ce3f3b0cecc38f0e3338c03
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 18143493217
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f2c0383fdc0cb0f23fc00f100c0cf00fc03f1
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccc33f0c03f3f38c03c338ccecf38f03
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 18143509217
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f2cfc83fdc0cb0f23fc00f100c0cf00fc03f1
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f0cfcf03330cfc3cf38fce303b0ce3338c03
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 18334085457
noncomputable def c800t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e300c0f100c003c30c7c02
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  decide +kernel
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 18335685457
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf1f0c80f130c7c3133c433c3cf0c3c00c003cf0f3f3c
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cffc03330fccef038cce300fcc3
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 18335045577
noncomputable def c802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xce03c8c0e3c38f3c00c003c30f00f1
noncomputable def c802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc03f30fff03f00c3033c0fcc3
noncomputable def c802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c802tl c802tr
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c802t⟩
theorem c802tl_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tl.values = true := by
  decide +kernel
theorem c802tr_closed : every (GhostNGram.checkLocal c802M c802S 1) c802tr.values = true := by
  decide +kernel
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c802tl c802tr (by decide +kernel) c802tl_closed c802tr_closed
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 18398621217
noncomputable def c803tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30d00c40f10037cf000c3c30fcc3ff0
noncomputable def c803tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc033c0cc0e3f34c323cc8f0e
noncomputable def c803t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c803tl c803tr
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803tl_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tl.values = true := by
  decide +kernel
theorem c803tr_closed : every (GhostNGram.checkLocal c803M c803S 1) c803tr.values = true := by
  decide +kernel
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c803tl c803tr (by decide +kernel) c803tl_closed c803tr_closed
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 18398637217
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd3f340f1003430df3c3ff000c3c30fcc0031
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfccc33f0c03f000cc033cc8c0e3c38f03
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 18655701217
noncomputable def c805tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc334ccd003700d033403103c4cf000c3c30f3c30f1
noncomputable def c805tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff03f0ccf3333ccc0cec338c32cf34fcd3038c33
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c805t⟩
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tl.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 1) c805tr.values = true := by
  decide +kernel
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 1) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 18652853257
noncomputable def c806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e30cc0f100c3c300c30ccd
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c806t⟩
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  decide +kernel
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 18652853457
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c4f3c00c3c300cf3f3c
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc03f30fcc33f334c0ef03bc33
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 18653181217
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc34c30d003c4c0f1f03c73c313f0c40c31000c0f0300f0c7fc31
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300ffc03f0c0cf3033000fff3020c03833020c33730cd3cc0b300e
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 2) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 2) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 18654141217
noncomputable def c809tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd33340f100c43310c37f30f3c3c3000c0c303cc3ff0
noncomputable def c809tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc03f3c3803330cc00e3038cc23008f023f0830e
noncomputable def c809t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c809tl c809tr
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c809t⟩
theorem c809tl_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tl.values = true := by
  decide +kernel
theorem c809tr_closed : every (GhostNGram.checkLocal c809M c809S 1) c809tr.values = true := by
  decide +kernel
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c809tl c809tr (by decide +kernel) c809tl_closed c809tr_closed
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 18654301217
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc333cccc0e3f34c023c08f0e
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 18654621217
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3403103c7cf000c3c30fcc3ff0
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc333cccc0e3f34c323cc8f0e
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 18654781217
noncomputable def c812tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ed78074b2d015f04410d40000074b2d0001044105400052d0415015e01d2cb4000220828100016820a05eb98000180000000006000b980001800000000ca040000e96281
noncomputable def c812tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x57a2086c17b5e8821b04af68e9683d6bdb68220f40028e9683d6bda3a5a0f5af6a20883d000b68220f4002a20883d015f4b410d5ed7d2d04352bda88220f4af6da0883d
noncomputable def c812tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2119500366901) c812tll c812tlr
noncomputable def c812trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2c1107a22bdb0441e88af6800030e7b5e000db44002800030e6bda0000c38af58003a4d6bd6000e935ed78e966c17b5f6821b040578e966c10016000e93405780036d1
noncomputable def c812trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15e00196dded780065b70016000266caf5800099b6bd6000266caf680747da6bda01d1f69af6d2d07a2000b4b41e88af6d2d07a2000a01d1f680000006597
noncomputable def c812tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1852943959970) c812trl c812trr
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23582508737) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1d2c01d29684110b41088200018000), (unpackWindows 9 3 5 0x3daf015ed7b4af6b5eb2bd6002c0028000), c812t⟩
theorem c812tll_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tll.values = true := by
  decide +kernel
theorem c812tlr_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tlr.values = true := by
  decide +kernel
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2119500366901) c812tll c812tlr (by decide +kernel) c812tll_closed c812tlr_closed
theorem c812trl_closed : every (GhostNGram.checkLocal c812M c812S 2) c812trl.values = true := by
  decide +kernel
theorem c812trr_closed : every (GhostNGram.checkLocal c812M c812S 2) c812trr.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1852943959970) c812trl c812trr (by decide +kernel) c812trl_closed c812trr_closed
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 2) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23582508737) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 18654941217
noncomputable def c813tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ad6b9ce735015ae739cd4ad6b9ce735000001d2cb400059ce41500014b39054002b9ce73500003a58a0400039c828100016720a05b198000180000000006000b980001800000000ca0400039ce415
noncomputable def c813tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x58003a4d2b5a01d2d15ad68074b456b5a3a59cd40568e967352b5a3a59cd40568074b456b5b4b39cd4056d2ce7352b5b4b39cd5ad6d9ce735015b6739cd4ad6d9ce735000b4b39cd40028e96735
noncomputable def c813tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 765257525) c813tll c813tlr
noncomputable def c813trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xad6d2ce6ba6b5b6739ae8056d2ce6ba015b6739ae8ad6b9ce6ba6b5ae739ae8ad6d9ce6ba000b4b39a88002b9ce6a2000b6739a88ad6800030e6b62000e934002800030e6b5a0000c38056b9ce6ba
noncomputable def c813trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ad680068b7015a001a2dcad680068b72b62000266c00000065970016000266dad8800099b2b5a01d1b69ad680036d2000a01d1b69ad68e966ba015a3a59ae8ad68e966ba015a000db49ad680746da
noncomputable def c813tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1844372629178) c813trl c813trr
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 745311058509) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3a5803a52ceb39ce7380018000), (unpackWindows 8 3 5 0x6b6256c5ad695ad015a002c0028000), c813t⟩
theorem c813tll_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tll.values = true := by
  decide +kernel
theorem c813tlr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tlr.values = true := by
  decide +kernel
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 765257525) c813tll c813tlr (by decide +kernel) c813tll_closed c813tlr_closed
theorem c813trl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trl.values = true := by
  decide +kernel
theorem c813trr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trr.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1844372629178) c813trl c813trr (by decide +kernel) c813trl_closed c813trr_closed
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 2) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 745311058509) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 18655741217
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f340f100c43310c37cf03fc3f3000c3c3033c3ff0
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccc03f0f38c330cccc0e3c38cf230c8f323fc80ce
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 18653189217
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccd0cf340cf13ffc000f10c334f0f03f3c03330000c0f0300fcc0f3f0
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc0c3f030cc33330fccc0f0e0fc38030e00c08300e0cc383033
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 2) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 18653349217
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf34fcd0337ff003c4ccdf3c3f3033c3c3000c0c303cc0ff0
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3300fcc330f380330ccc30e3c3800e03083c230380ce
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 18653829217
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf3c3ff003c4f3000c0c30f0c3f30
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00ccc333ccc30e3f343023038f0e
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 18653989217
noncomputable def c818tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x334ccd00c40f10037f30f3c3c3000c0c303cc3ff0
noncomputable def c818tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3300fcf0e00ccc333c08c0e0008c020c0830e
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c818t⟩
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  decide +kernel
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 18654149217
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff003c40cd3cc3f3000c0c30f0c3cf0
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00ccc333ccc30e00083023038f0e
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 18654309217
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf3c3ff003c4f3000c0c30f0c3f30
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00ccc333ccc30e3f343023038f0e
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 18654629217
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10337cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03330ccf33303830e0f34fcd0cc8f0e
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 1) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 18654789217
noncomputable def c822tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc3f0f03f3c3fcf00ccc03f30000c0f030fc0c0f0f0
noncomputable def c822tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cf34f0cd0333433cd0c3c43cf13ffc3fff0003c430cd
noncomputable def c822tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c822tll c822tlr
noncomputable def c822trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc38f30e03c383f0e3c038030e3ff3403320c038330e
noncomputable def c822trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc003f0c0fc0c3f3cccc3f333c0cc0c330ccccff33
noncomputable def c822tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c822trl c822trr
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c822t⟩
theorem c822tll_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tll.values = true := by
  decide +kernel
theorem c822tlr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tlr.values = true := by
  decide +kernel
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c822tll c822tlr (by decide +kernel) c822tll_closed c822tlr_closed
theorem c822trl_closed : every (GhostNGram.checkLocal c822M c822S 2) c822trl.values = true := by
  decide +kernel
theorem c822trr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822trr.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c822trl c822trr (by decide +kernel) c822trl_closed c822trr_closed
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 2) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 18654949217
noncomputable def c823tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc3f0f03f3c3fcf00ccc03f30000c0f030fc0c0f0f0
noncomputable def c823tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3433cd3cf343fcd0c334f0cd3ffc3fff0003c40ccd
noncomputable def c823tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c823tll c823tlr
noncomputable def c823trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc38f30e03c383f0e3c038030e0c3c83cf20c038330e
noncomputable def c823trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc003f0c0fc0c3f3cccc3f333c0cc0c330ccccff33
noncomputable def c823tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c823trl c823trr
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c823t⟩
theorem c823tll_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tll.values = true := by
  decide +kernel
theorem c823tlr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tlr.values = true := by
  decide +kernel
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c823tll c823tlr (by decide +kernel) c823tll_closed c823tlr_closed
theorem c823trl_closed : every (GhostNGram.checkLocal c823M c823S 2) c823trl.values = true := by
  decide +kernel
theorem c823trr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823trr.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c823trl c823trr (by decide +kernel) c823trl_closed c823trr_closed
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 2) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 18655589217
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdf3c3ff003c4f3000c0c30f0c3f30
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f00ccc333ccc30e3f343323038f0e
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 18655749217
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337ff003c40cd3cc3f3000c0c30f0c3cf0
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03330ccf33303830e0cc80f20fc8f0e
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 18652933257
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f40ff1f00f4ffcc3cf300fcc003c4f0cc03fc0fff000fc000303c0c0f0f03cfc003cc
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f0ffcc003f0c0cc33ce0ff3833f30fff40ffdf3ff7c3fd0c3f403fd0cff4300e
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 2) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 18652933277
noncomputable def c827tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc00ff03cfc3f3f00ffc0f0f0fc3c3f030000c0f0300c3c033f0
noncomputable def c827tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fd3cff4f0fd03fc430fd00ff43fcc3ff30f3cc00f3033cc03f3000f1
noncomputable def c827tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61644) c827tll c827tlr
noncomputable def c827trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfce33f3bc3ce00f38c3ce0cf3800ce3033bc00e0fff4fffd0c03bc0ce
noncomputable def c827trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f03cfc33f30fcccff330ffcc33333ccccf0330ff38303300ccc0f33
noncomputable def c827tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249806) c827trl c827trr
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c827t⟩
theorem c827tll_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tll.values = true := by
  decide +kernel
theorem c827tlr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tlr.values = true := by
  decide +kernel
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61644) c827tll c827tlr (by decide +kernel) c827tll_closed c827tlr_closed
theorem c827trl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827trl.values = true := by
  decide +kernel
theorem c827trr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827trr.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249806) c827trl c827trr (by decide +kernel) c827trl_closed c827trr_closed
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 2) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 18652933457
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc0e30cc0f100c3c300ff0cfd
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 1) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part174
