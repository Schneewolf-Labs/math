import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c685M : Machine 4 := unpackMachine4 5112775207
noncomputable def c685tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc43fc0cff033cc0000000cc00f3000fc0
noncomputable def c685tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c43cf1cf3c730f103cc4c0f10c3c4f0f1
noncomputable def c685tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c685tlll c685tllr
noncomputable def c685tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc80cf2333c800f233ff4c032303c8cf3d30cf40f3dcffc733f103fc43ff100cf40ffd
noncomputable def c685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c685tll c685tlr
noncomputable def c685trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cfbc03e30cfb003eccfc80ff233fc8c03e
noncomputable def c685trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff833feccff803fef3cf8c0fe333f8c3fe
noncomputable def c685trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53054) c685trll c685trlr
noncomputable def c685trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f33cf0ff3cfccf3c33f3ccf0cf3cc0cf0fc3f3f0f0cc3f30330c03f300fccc3f30cf
noncomputable def c685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53246) c685trl c685trr
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0xfcc3300), c685t⟩
theorem c685tlll_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tlll.values = true := by
  decide +kernel
theorem c685tllr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tllr.values = true := by
  decide +kernel
theorem c685tll_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c685tlll c685tllr (by decide +kernel) c685tlll_closed c685tllr_closed
theorem c685tlr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tlr.values = true := by
  decide +kernel
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c685tll c685tlr (by decide +kernel) c685tll_closed c685tlr_closed
theorem c685trll_closed : every (GhostNGram.checkLocal c685M c685S 2) c685trll.values = true := by
  decide +kernel
theorem c685trlr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685trlr.values = true := by
  decide +kernel
theorem c685trl_closed : every (GhostNGram.checkLocal c685M c685S 2) c685trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53054) c685trll c685trlr (by decide +kernel) c685trll_closed c685trlr_closed
theorem c685trr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685trr.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 2) c685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53246) c685trl c685trr (by decide +kernel) c685trl_closed c685trr_closed
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 2) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 5186247207
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcf2c00cc0f03cb0f20000031c0c4cf2
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 5506255207
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cb00300c4000300000d
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 5506263207
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cb00300c4000300000d
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 5506271227
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c400d0000c000030032
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 5506271247
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c400d0000c000030032
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 5506271267
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c400d0000c000030032
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 5506271287
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0f2000f00300c400d0000c000030032
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 5506271327
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c400d0000c000030032
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 5506271347
noncomputable def c694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c400d0000c000030032
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c694t⟩
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  decide +kernel
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 5506271367
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c400d0000c000030032
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 5506271387
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0f2000f00300c400d0000c000030032
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 5506271427
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c400d0000c0000f0032
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 5506271467
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0df03400d00c7031c03703c30f3c000000c0000f3c3c
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0fc00cc03f00f0f233cbc32c0c8c3203cbcf2
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 5506271487
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c400d0000c0000f0032
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 5506271527
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc80310cc400d030003c0000c003c0033c
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc30ccc3303f30303cb003300cf03
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 5506271567
noncomputable def c701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c400d0000c0000f0032
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c701t⟩
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  decide +kernel
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 5506271587
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc803100340323c0003c0000c000c0033c
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc30ccc3303cf03c00cc03cc0c0c3
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 5506279207
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003c00c00d0000c0000c40f2
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 5506295207
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cb00300c4000300000d
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 5506303207
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cb00300c4000300000d
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 5506311227
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c400d0000c000030032
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 5506311247
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c400d0000c000030032
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 5506311267
noncomputable def c708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c400d0000c000030032
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c708t⟩
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  decide +kernel
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 5506311287
noncomputable def c709t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0f2000f00300c400d0000c000030032
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c709t⟩
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  decide +kernel
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 5506311327
noncomputable def c710t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c400d0000c000030032
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c710t⟩
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  decide +kernel
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 5506311347
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c400d0000c000030032
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 5506311367
noncomputable def c712t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c400d0000c000030032
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c712t⟩
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  decide +kernel
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 5506311387
noncomputable def c713t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0f2000f00300c400d0000c000030032
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c713t⟩
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  decide +kernel
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 5506311427
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c400d0000c0000f0032
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 5506311467
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x32fc0f0003100034303c000003000000f0f03c
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03cf003fc00cc0033c0cbf032003c83003
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12338) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 2) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12338) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 5506311487
noncomputable def c716t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c400d0000c0000f0032
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c716t⟩
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  decide +kernel
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 5506311527
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x340310cc40c00000c003c0003c
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f0c3303f30303cb003300cf03
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 5506311567
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c400d0000c0000f0032
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 5506311587
noncomputable def c719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc80310034f000000c000c0003c
noncomputable def c719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f0c3303cf03c00cc03cc0c0c3
noncomputable def c719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c719tl c719tr
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c719t⟩
theorem c719tl_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tl.values = true := by
  decide +kernel
theorem c719tr_closed : every (GhostNGram.checkLocal c719M c719S 1) c719tr.values = true := by
  decide +kernel
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c719tl c719tr (by decide +kernel) c719tl_closed c719tr_closed
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 5506319207
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c003c00c00d0000c0000c40f2
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 5506335207
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cb00300c4000300003d
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 5525543207
noncomputable def c722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fc30cc0fc00c0f2033b3033cc403130c43000000c003c0003d
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c722t⟩
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  decide +kernel
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 5535143207
noncomputable def c723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fc30cc0f0c0c0cec00f30300f4c313cc4f000000c0000c40f2
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c723t⟩
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 1) c723t.values = true := by
  decide +kernel
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 5557543207
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc4c310cc43c00000c003c00031
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f3c3303f30303c80fec00f0c3
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 5567143207
noncomputable def c725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf4c313cc4f000000c000c00031
noncomputable def c725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f3c3303f0c303fb003cc0c3c3
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c725t⟩
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tl.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tr.values = true := by
  decide +kernel
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 5506351247
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d00c703100f4c0c0000c00f003c0c
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0fc00fc03303ccf230cbc3203cbcf2
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 5506351267
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f403d00c7031c0f700c3033c000000c000033c0c
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0fc00cc03f00f0f233cbc32c0c8c3203cbcf2
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 1) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 5506351287
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00fc0300c403d0000c003030c32
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 5506351327
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03303cc3203cb00330300310000c00003003d
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 5506351347
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00fc0300c403d0000c003030c32
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 5506351387
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc0f000f003f00c03d30c8c0c0000c0000c40f2
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 5506351427
noncomputable def c732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc00fc03f0cbc3d30c80f200f7c3c00c7c000000c0030f0c3d
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c732t⟩
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  decide +kernel
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 5506351467
noncomputable def c733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fc00fc03f0cbc3d30c80f200f7c3c00c7c000000c0030f0c3d
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c733t⟩
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  decide +kernel
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 5506351487
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00fc0300c403d0000c0030f0c32
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 5506351527
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3d30c80fc00c43310f00c3c0000c003c00f3c
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3fcc3cf0ffc3cc0ff0303cb003f00f0c3
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 5506351587
noncomputable def c736t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f033fc03000f003003c03d30c8c3c0000c0000c40f2
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c736t⟩
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  decide +kernel
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 5506359227
noncomputable def c737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cb003300c0310000c00003003d
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c737t⟩
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  decide +kernel
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 5506359247
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cb003300c0310000c00003003d
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 5506359267
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c403d0000c000030032
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 5506359287
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003c00cc0300c403d0000c0000300f2
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 5506359327
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cb003300c0310000c00003003d
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 5506359347
noncomputable def c742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cb003300c0310000c00003003d
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c742t⟩
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  decide +kernel
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 5506359367
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0f2c00cc0300c403d0000c000030032
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 5506359387
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c003c00cc0300c403d0000c0000300f2
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 5506359427
noncomputable def c745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cb003300c0310000c0000f003d
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c745t⟩
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  decide +kernel
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 5506359467
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf7c3c00c403c0000c00f000c3c
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303cc03f00c0f2f0f4c32f0cb003
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 5506359487
noncomputable def c747t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cb003300c0310000c0000f003d
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c747t⟩
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  decide +kernel
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 5506359527
noncomputable def c748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3f0c3303f303c00cc033c0c03d00c433103000003000f0000f00f2
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c748t⟩
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  decide +kernel
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 5506359567
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03cb003300c0310000c0000f003d
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 5506359587
noncomputable def c750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3f0c3303cf03300f303030c0f200c403d3c00000300030000f3003
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c750t⟩
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  decide +kernel
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 5506375207
noncomputable def c751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3f30303cb003c30c0310cc4f000000c00030003d
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c751t⟩
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  decide +kernel
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 5525583207
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf400f20c0c40c31003c43c0000c00300000000c000330000031
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c30cf3003c300f3303ccc03c0c0cc0030033b0003c300cc303
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 2) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 5535183207
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c803f20c0c400f1000f4cc000f000300000000c000030000031
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c30cf3003c300f3303c0303c0c0f0c03c000cc0033300cc303
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 2) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 2) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 5557583207
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf2030f400f2003c4303103cc4003d00f003c000fc00300000000c000330000031
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3c30cf3303cc00f0c03c3c0f33c0ccc03c3c0cc003003fb0003c300cc3c3
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 2) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 2) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 5567183207
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf200fc800f10c0c40c31000f43c0003c00300000000c000330000031
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c30cf3003c300f3303f0f0333c0f0c03c000cc0033300c03c3
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 254) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 2) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 2) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 254) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 5506391207
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc0f03cb00300c4000300003d
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 5506399207
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3c0c3c00f303c30c03100f43000000c003c000f2
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 5573447327
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0cec00cc31000000c00c40f2
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 5573447387
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f0338003c00cc31000000c00c40f2
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 5573447527
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fc30cc0fc00c0f2033b3030cc403130c403c00000c00cf0f31
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 5573447587
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fc30cc0fcc0c0cec00c0c33cc4c310cc433c000003c00c40f2
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 5576695207
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0cec00c00d000003130c40f2
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 5576775207
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf0fc30cc0fc00c0f2033b30300f43313cc403100000c030c433d
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 5579895207
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c00e033b0030034032000003130c40f2
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 5579975207
noncomputable def c765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33203c803d0cf403230c433100000c000c4f31
noncomputable def c765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3f0c3330cc0f300f3030c380cec00cf03
noncomputable def c765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c765tl c765tr
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765tl_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tl.values = true := by
  decide +kernel
theorem c765tr_closed : every (GhostNGram.checkLocal c765M c765S 1) c765tr.values = true := by
  decide +kernel
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c765tl c765tr (by decide +kernel) c765tl_closed c765tr_closed
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 5589447207
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0fc00f303c30cf3103c8031000030030c40ce
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 5592647207
noncomputable def c767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0fc00f303c30cf3103c8c3100000310cc40ce
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c767t⟩
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  decide +kernel
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 5595895207
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0fc30f003cc0ccc303c830d0cc8c3100000313cc40ce
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 5595975207
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c3ccc3303f303033b003c30c3323cc433d30c400003000310cc40f2
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 5599047207
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0f0c0f303c30c0f20338c3100000313cc7003
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 5605447327
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c80fec00c031000000c3030c31
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 5605447527
noncomputable def c772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc403130c4f3c00003c030f00fc
noncomputable def c772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3f3c3303f30303c80fec00f0c3
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c772t⟩
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tl.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tr.values = true := by
  decide +kernel
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 5621447207
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0fc30f003cc0f3c303c83313cc403100003c030c40fe
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 5624647207
noncomputable def c774tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3aaad9b66a4ea7366d9a9729cd9b66a6aa7366d9a90000d9b4a0400380089a9000000004000000002281000089b4a04003b66d9a9
noncomputable def c774tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x729c00426a5caac26d9a9aaab09b66a4ea700109a9729d09b66a6aa7426d9a9aaaad9b66a4003c26d9a93a9d09b66a4eaac26d9a9
noncomputable def c774tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1969970665897) c774tlll c774tllr
noncomputable def c774tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x555536ceae80004db369e01d536ceae94e54db3aba00000114e080004da53823aaa00426a5caa80109a9aaaa00426a4000011369e
noncomputable def c774tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x75000040b01d4084db594e502136d65554084db594e54db36d65394084eae95550213aba01d536cdb595554db36d6
noncomputable def c774tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31409126074) c774tlrl c774tlrr
noncomputable def c774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931046812073) c774tll c774tlr
noncomputable def c774trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x555536cdcdd555011373701d536cdcdd4e54db37375394000208c0750113737000e89b545c003b66d517000f09b545d4e50113737
noncomputable def c774trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xaa9c89b553eaa7000854f3a9c89b553dca7226d54f5554000210cea7000854f5394084dcdd55502137375394000210dca7000854f
noncomputable def c774trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31409125175) c774trll c774trlr
noncomputable def c774trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x729d09b553dcaab66d54faaaad9b553cea7426d54f729cd9b553eaa7366d54f72aa89b553eaaaa26d54f3a9cd9b553ceaab66d54f
noncomputable def c774trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2aaa801054faa9c004153ceaa801054f72aa004153cea7001054f3aab09b553dcaac26d54faaab09b553dca7001054f
noncomputable def c774trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2931116397903) c774trrl c774trrr
noncomputable def c774tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1007877018959) c774trl c774trr
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939533591) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x109cdb302260042136b66d44da00200010000), (unpackWindows 11 3 5 0x15555caa9d55aa9ce538ea72aaa539403a80038000), c774t⟩
theorem c774tlll_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tlll.values = true := by
  decide +kernel
theorem c774tllr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tllr.values = true := by
  decide +kernel
theorem c774tll_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1969970665897) c774tlll c774tllr (by decide +kernel) c774tlll_closed c774tllr_closed
theorem c774tlrl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tlrl.values = true := by
  decide +kernel
theorem c774tlrr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tlrr.values = true := by
  decide +kernel
theorem c774tlr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31409126074) c774tlrl c774tlrr (by decide +kernel) c774tlrl_closed c774tlrr_closed
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931046812073) c774tll c774tlr (by decide +kernel) c774tll_closed c774tlr_closed
theorem c774trll_closed : every (GhostNGram.checkLocal c774M c774S 2) c774trll.values = true := by
  decide +kernel
theorem c774trlr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774trlr.values = true := by
  decide +kernel
theorem c774trl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31409125175) c774trll c774trlr (by decide +kernel) c774trll_closed c774trlr_closed
theorem c774trrl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774trrl.values = true := by
  decide +kernel
theorem c774trrr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774trrr.values = true := by
  decide +kernel
theorem c774trr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2931116397903) c774trrl c774trrr (by decide +kernel) c774trrl_closed c774trrr_closed
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1007877018959) c774trl c774trr (by decide +kernel) c774trl_closed c774trr_closed
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939533591) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 5631047207
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303cf0f0f0f303c30f3c303f8f3103c8c3100000310cc7003
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 5637447327
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc0f30380cec00cc3130c800c000300000c40f2
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 5637447527
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc4c3200c4c310cc70c000f33000003000030033c
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0ffc0f0c3f30f003f00cf0e03c8c0e033b303
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 1) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 5653447227
noncomputable def c778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f303b003f00cc32000000c00c40f2
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c778t⟩
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  decide +kernel
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 5653447247
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f303b003f00cc32000000c00c40f2
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 5653447267
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc0f303b003300cc3203c8031000000c00c800e
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 5653447287
noncomputable def c781t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03303f0033038003300cc3203c8031000000c00c800e
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c781t⟩
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  decide +kernel
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 5653447327
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f303b003f00cc32000000c00c40f2
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 5653447347
noncomputable def c783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f303b003f00cc32000000c00c40f2
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c783t⟩
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  decide +kernel
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 5653447367
noncomputable def c784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00cc0f303b003300cc3203c8031000000c00c800e
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c784t⟩
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 1) c784t.values = true := by
  decide +kernel
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 5653447387
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c03303f0033038003300cc3203c8031000000c00c800e
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 5653447447
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3038c323cc80f200c4c31000030000f0f31
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc30fcc3303f303033b003f00ff03
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 1) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 1) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 5653447467
noncomputable def c787t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f303b003f00cc32000003c00c40f2
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c787t⟩
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 1) c787t.values = true := by
  decide +kernel
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 5653447487
noncomputable def c788t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03303cc0ec00cc0330c80f2000003c00c400e
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c788t⟩
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 1) c788t.values = true := by
  decide +kernel
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 5653447527
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e30c8f3203c803100000c000f0331
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3fcc3303ff03c00fc03cc0f0c3
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 1) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 1) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 5653447567
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f303b003f00cc32000003c00c40f2
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 5653447587
noncomputable def c791tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c380f2303830e30c8332000003c00c4f32
noncomputable def c791tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f330fcc3303c0c3f00f303fc0f0c3
noncomputable def c791t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c791tl c791tr
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791tl_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tl.values = true := by
  decide +kernel
theorem c791tr_closed : every (GhostNGram.checkLocal c791M c791S 1) c791tr.values = true := by
  decide +kernel
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c791tl c791tr (by decide +kernel) c791tl_closed c791tr_closed
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 5656695207
noncomputable def c792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f303b003f00cc32000003100340f2
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c792t⟩
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  decide +kernel
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 5656775207
noncomputable def c793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e30c8f3203c833100000c000c403d
noncomputable def c793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3fcc3303ff03c00fc03cc0f0c3
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c793t⟩
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tl.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 1) c793tr.values = true := by
  decide +kernel
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 1) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 5669503207
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c03303c0f230fb0030034c0d0003c0000c4c32
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 5685447227
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3ec00fc0300c4c32000000c03300f2
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 5685447267
noncomputable def c796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8f3203c803e00c433100000c00330c32
noncomputable def c796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fc30fcc3303f3033cfb003f00ff03
noncomputable def c796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c796tl c796tr
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c796t⟩
theorem c796tl_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tl.values = true := by
  decide +kernel
theorem c796tr_closed : every (GhostNGram.checkLocal c796M c796S 1) c796tr.values = true := by
  decide +kernel
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c796tl c796tr (by decide +kernel) c796tl_closed c796tr_closed
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 5685447287
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf8f3e00f8f3203c8c3e30c833100c80cc00000c000c4332
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3cf0f003ccc3f30cc0f030cf03fc0c303300fc03cc0f0c3
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
noncomputable def c798M : Machine 4 := unpackMachine4 5685447327
noncomputable def c798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8f3203c803100003000330c32
noncomputable def c798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3fcc3303ff03c00fc03cc0f0c3
noncomputable def c798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c798tl c798tr
noncomputable def c798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c798t⟩
theorem c798tl_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tl.values = true := by
  decide +kernel
theorem c798tr_closed : every (GhostNGram.checkLocal c798M c798S 1) c798tr.values = true := by
  decide +kernel
theorem c798t_closed : every (GhostNGram.checkLocal c798M c798S 1) c798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c798tl c798tr (by decide +kernel) c798tl_closed c798tr_closed
noncomputable def c798 : VerifiedNonhalting4 := ⟨c798M,
  GhostNGram.check_neverHalts c798M c798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c798t_closed)⟩
noncomputable def c799M : Machine 4 := unpackMachine4 5685447347
noncomputable def c799tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8f3203c833100000cc00c4c32
noncomputable def c799tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3fcc3303ff03c00fc03cc0f0c3
noncomputable def c799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c799tl c799tr
noncomputable def c799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c799t⟩
theorem c799tl_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tl.values = true := by
  decide +kernel
theorem c799tr_closed : every (GhostNGram.checkLocal c799M c799S 1) c799tr.values = true := by
  decide +kernel
theorem c799t_closed : every (GhostNGram.checkLocal c799M c799S 1) c799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c799tl c799tr (by decide +kernel) c799tl_closed c799tr_closed
noncomputable def c799 : VerifiedNonhalting4 := ⟨c799M,
  GhostNGram.check_neverHalts c799M c799S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c799t_closed)⟩
noncomputable def c800M : Machine 4 := unpackMachine4 5685447367
noncomputable def c800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83323cc80f200c433100000c00330c32
noncomputable def c800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3ccc3f30cc0fcc0ff033cfb003f00f0c3
noncomputable def c800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c800tl c800tr
noncomputable def c800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c800t⟩
theorem c800tl_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tl.values = true := by
  decide +kernel
theorem c800tr_closed : every (GhostNGram.checkLocal c800M c800S 1) c800tr.values = true := by
  decide +kernel
theorem c800t_closed : every (GhostNGram.checkLocal c800M c800S 1) c800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c800tl c800tr (by decide +kernel) c800tl_closed c800tr_closed
noncomputable def c800 : VerifiedNonhalting4 := ⟨c800M,
  GhostNGram.check_neverHalts c800M c800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c800t_closed)⟩
noncomputable def c801M : Machine 4 := unpackMachine4 5685447387
noncomputable def c801tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3e30f8c323cc80f200c433100000c00330032
noncomputable def c801tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f3c3ff03c30fcc30c0f303c00cc03f00cf03
noncomputable def c801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c801tl c801tr
noncomputable def c801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c801t⟩
theorem c801tl_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tl.values = true := by
  decide +kernel
theorem c801tr_closed : every (GhostNGram.checkLocal c801M c801S 1) c801tr.values = true := by
  decide +kernel
theorem c801t_closed : every (GhostNGram.checkLocal c801M c801S 1) c801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c801tl c801tr (by decide +kernel) c801tl_closed c801tr_closed
noncomputable def c801 : VerifiedNonhalting4 := ⟨c801M,
  GhostNGram.check_neverHalts c801M c801S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c801t_closed)⟩
noncomputable def c802M : Machine 4 := unpackMachine4 5685447467
noncomputable def c802t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30fb003f00cc3200000fc00c40f2
noncomputable def c802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c802t⟩
theorem c802t_closed : every (GhostNGram.checkLocal c802M c802S 1) c802t.values = true := by
  decide +kernel
noncomputable def c802 : VerifiedNonhalting4 := ⟨c802M,
  GhostNGram.check_neverHalts c802M c802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c802t_closed)⟩
noncomputable def c803M : Machine 4 := unpackMachine4 5685447487
noncomputable def c803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30fb003f00cc3200000fc00c40f2
noncomputable def c803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c803t⟩
theorem c803t_closed : every (GhostNGram.checkLocal c803M c803S 1) c803t.values = true := by
  decide +kernel
noncomputable def c803 : VerifiedNonhalting4 := ⟨c803M,
  GhostNGram.check_neverHalts c803M c803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c803t_closed)⟩
noncomputable def c804M : Machine 4 := unpackMachine4 5685447527
noncomputable def c804tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf8f3203c8c3e00c433100003c003f0c32
noncomputable def c804tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fcf0ffc3303f0c3f00f303fc0fcc3
noncomputable def c804t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c804tl c804tr
noncomputable def c804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c804t⟩
theorem c804tl_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tl.values = true := by
  decide +kernel
theorem c804tr_closed : every (GhostNGram.checkLocal c804M c804S 1) c804tr.values = true := by
  decide +kernel
theorem c804t_closed : every (GhostNGram.checkLocal c804M c804S 1) c804t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c804tl c804tr (by decide +kernel) c804tl_closed c804tr_closed
noncomputable def c804 : VerifiedNonhalting4 := ⟨c804M,
  GhostNGram.check_neverHalts c804M c804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c804t_closed)⟩
noncomputable def c805M : Machine 4 := unpackMachine4 5685447547
noncomputable def c805tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x522f28101d91a46ca0000000228100019888a04000469179c000000004000005b3110000000a45e700760291b28
noncomputable def c805tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3b1598d3728003e628db23b14005372800046d989e00000114e08000444538200011794e080038008db2
noncomputable def c805tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1025731761) c805tll c805tlr
noncomputable def c805trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7d8000a23000e000985c003e622617000f48bd85c076000040b3b1400523b8003e6348ee3b1598d23b80765b3140b
noncomputable def c805trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x62b76cc694d8ad8000a5362a56cc694cec5663494701d80a454fc076469153f3b14005251d8a90000a53
noncomputable def c805tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33784273443) c805trl c805trr
noncomputable def c805t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 939608302) c805tl c805tr
noncomputable def c805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x11b6691b663400296cc63488291a45f98880010000), (unpackWindows 4 3 5 0x1d876280038000), c805t⟩
theorem c805tll_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tll.values = true := by
  decide +kernel
theorem c805tlr_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tlr.values = true := by
  decide +kernel
theorem c805tl_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1025731761) c805tll c805tlr (by decide +kernel) c805tll_closed c805tlr_closed
theorem c805trl_closed : every (GhostNGram.checkLocal c805M c805S 2) c805trl.values = true := by
  decide +kernel
theorem c805trr_closed : every (GhostNGram.checkLocal c805M c805S 2) c805trr.values = true := by
  decide +kernel
theorem c805tr_closed : every (GhostNGram.checkLocal c805M c805S 2) c805tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33784273443) c805trl c805trr (by decide +kernel) c805trl_closed c805trr_closed
theorem c805t_closed : every (GhostNGram.checkLocal c805M c805S 2) c805t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 939608302) c805tl c805tr (by decide +kernel) c805tl_closed c805tr_closed
noncomputable def c805 : VerifiedNonhalting4 := ⟨c805M,
  GhostNGram.check_neverHalts c805M c805S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c805t_closed)⟩
noncomputable def c806M : Machine 4 := unpackMachine4 5685447587
noncomputable def c806tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf8f3e3cc80f230f833130c80fc00000c000c4332
noncomputable def c806tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303cf0fcf0cfc3ff0ccc3f30ff03f00f303c30c3c3
noncomputable def c806t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c806tl c806tr
noncomputable def c806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c806t⟩
theorem c806tl_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tl.values = true := by
  decide +kernel
theorem c806tr_closed : every (GhostNGram.checkLocal c806M c806S 1) c806tr.values = true := by
  decide +kernel
theorem c806t_closed : every (GhostNGram.checkLocal c806M c806S 1) c806t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c806tl c806tr (by decide +kernel) c806tl_closed c806tr_closed
noncomputable def c806 : VerifiedNonhalting4 := ⟨c806M,
  GhostNGram.check_neverHalts c806M c806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c806t_closed)⟩
noncomputable def c807M : Machine 4 := unpackMachine4 5688695207
noncomputable def c807tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8f3203c80cd000030000c4c32
noncomputable def c807tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3fcc3303ff03c00fc03cc0f0c3
noncomputable def c807t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c807tl c807tr
noncomputable def c807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c807t⟩
theorem c807tl_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tl.values = true := by
  decide +kernel
theorem c807tr_closed : every (GhostNGram.checkLocal c807M c807S 1) c807tr.values = true := by
  decide +kernel
theorem c807t_closed : every (GhostNGram.checkLocal c807M c807S 1) c807t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c807tl c807tr (by decide +kernel) c807tl_closed c807tr_closed
noncomputable def c807 : VerifiedNonhalting4 := ⟨c807M,
  GhostNGram.check_neverHalts c807M c807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c807t_closed)⟩
noncomputable def c808M : Machine 4 := unpackMachine4 5688775207
noncomputable def c808tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cf8f3203c8c3e0cc40fd00003c000c4c32
noncomputable def c808tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0fcf0ffc3303f0c3f00f303fc0fcc3
noncomputable def c808t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c808tl c808tr
noncomputable def c808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c808t⟩
theorem c808tl_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tl.values = true := by
  decide +kernel
theorem c808tr_closed : every (GhostNGram.checkLocal c808M c808S 1) c808tr.values = true := by
  decide +kernel
theorem c808t_closed : every (GhostNGram.checkLocal c808M c808S 1) c808t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c808tl c808tr (by decide +kernel) c808tl_closed c808tr_closed
noncomputable def c808 : VerifiedNonhalting4 := ⟨c808M,
  GhostNGram.check_neverHalts c808M c808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c808t_closed)⟩
noncomputable def c809M : Machine 4 := unpackMachine4 5826255207
noncomputable def c809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fcf2c3c8cf2c0cc00dc0340310000c00c0c40f2
noncomputable def c809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c809t⟩
theorem c809t_closed : every (GhostNGram.checkLocal c809M c809S 1) c809t.values = true := by
  decide +kernel
noncomputable def c809 : VerifiedNonhalting4 := ⟨c809M,
  GhostNGram.check_neverHalts c809M c809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c809t_closed)⟩
noncomputable def c810M : Machine 4 := unpackMachine4 5826295207
noncomputable def c810t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f3003400f2300cc0031000003000cc000000d
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c810t⟩
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 2) c810t.values = true := by
  decide +kernel
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 5845503207
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c400310c0c40c3100c033300000033000cf00330c0
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f330ccc3330c03c00ce33034c30d003c8c033
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 2) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 2) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 5855103207
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c313003400310c0c40c31ccc0030c0000033000cf00330c0
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf03c033330ccc300f00338c03300c34c30d003c8cc33
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 2) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 2) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 5880703207
noncomputable def c813tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf1bc6ec400046f128100014bc4a040760002a2d931e00010832c7800042000000000400ec58000100931e00010200000002281
noncomputable def c813tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b334bc6ec4ec952f1bb193254bc6ec72c952f1bb193331bc6ec72ccc6f1bb193251bc6ec72c946f1bb13b331bc6ec4003d2f1bb1
noncomputable def c813tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016102591409) c813tlll c813tllr
noncomputable def c813tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x665800228f64cc8114bb1cb320452ec59260008a3d93240452ec72c90114bb1cb334bc6ec40038054bb13b240452ec4ecc8114bb1
noncomputable def c813tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x19962297cca665978df3280762297cca64988a5f3280765e37cca00017894e080005e3789e00002a5e2799265e37cca
noncomputable def c813tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 283522) c813tlrl c813tlrr
noncomputable def c813tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2528883186609) c813tll c813tlr
noncomputable def c813trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1d978de51c0038002617000f1bc585c003d2f161764988a5e39999622978e6649978de3999965e378e601d88a5e398076000058b
noncomputable def c813trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x66580021f4d996229794764980009f4d92600087d366582a5e51c0762297947665978de51c0760a9794764982a5e51d9262297947
noncomputable def c813trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1728286259527) c813trll c813trlr
noncomputable def c813trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x93334bc597e4c952f165fcb254bc597ceccd2f165f93331bc597f2ccc6f165f93251bc597f2c946f165f3b331bc597cec952f165f
noncomputable def c813trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32cc811465fcb24045197cecc811465f9332045197cec9011465f3b24015197e4c9005465fcb24015197e4c9011465f
noncomputable def c813trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3490955859551) c813trrl c813trrr
noncomputable def c813tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016102590047) c813trl c813trr
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31774177510) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x114b8a97bc6e045002a52f18de200200010000), (unpackWindows 11 3 5 0x196664cc9d99cb252648ec9332c649803b00038000), c813t⟩
theorem c813tlll_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tlll.values = true := by
  decide +kernel
theorem c813tllr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tllr.values = true := by
  decide +kernel
theorem c813tll_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016102591409) c813tlll c813tllr (by decide +kernel) c813tlll_closed c813tllr_closed
theorem c813tlrl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tlrl.values = true := by
  decide +kernel
theorem c813tlrr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tlrr.values = true := by
  decide +kernel
theorem c813tlr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 283522) c813tlrl c813tlrr (by decide +kernel) c813tlrl_closed c813tlrr_closed
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2528883186609) c813tll c813tlr (by decide +kernel) c813tll_closed c813tlr_closed
theorem c813trll_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trll.values = true := by
  decide +kernel
theorem c813trlr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trlr.values = true := by
  decide +kernel
theorem c813trl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1728286259527) c813trll c813trlr (by decide +kernel) c813trll_closed c813trlr_closed
theorem c813trrl_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trrl.values = true := by
  decide +kernel
theorem c813trrr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trrr.values = true := by
  decide +kernel
theorem c813trr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3490955859551) c813trrl c813trrr (by decide +kernel) c813trrl_closed c813trrr_closed
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 2) c813tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016102590047) c813trl c813trr (by decide +kernel) c813trl_closed c813trr_closed
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 2) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31774177510) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 5883903207
noncomputable def c814tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2f0c400dc0370310000c0000c4c31
noncomputable def c814tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfeffc80fec3fb3f233cbcf20fc8ff2
noncomputable def c814tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c814tll c814tlr
noncomputable def c814trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fc0cc00fc03fffe0ffb3fe3ff8033
noncomputable def c814trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3fccf033f0cf333c3cf
noncomputable def c814tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15375) c814trl c814trr
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c814t⟩
theorem c814tll_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tll.values = true := by
  decide +kernel
theorem c814tlr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tlr.values = true := by
  decide +kernel
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c814tll c814tlr (by decide +kernel) c814tll_closed c814tlr_closed
theorem c814trl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814trl.values = true := by
  decide +kernel
theorem c814trr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814trr.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15375) c814trl c814trr (by decide +kernel) c814trl_closed c814trr_closed
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 5848711207
noncomputable def c815tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf00d00034c00d0c037f0000000330003c0000031
noncomputable def c815tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03c30333c0cc300e0c0c800f200038c033
noncomputable def c815t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c815tl c815tr
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0x3c3300), c815t⟩
theorem c815tl_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tl.values = true := by
  decide +kernel
theorem c815tr_closed : every (GhostNGram.checkLocal c815M c815S 2) c815tr.values = true := by
  decide +kernel
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 2) c815t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c815tl c815tr (by decide +kernel) c815tl_closed c815tr_closed
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 5883911207
noncomputable def c816tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c323037c0d00cb0310037c000000c0000c700d
noncomputable def c816tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e30f8ff2ffc803ef3c83f203cb0f233cb3f2
noncomputable def c816tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c816tll c816tlr
noncomputable def c816trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc33fff8033c0cc3fecff8cfe03fb0fef3f8ffe
noncomputable def c816trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfc03cc0ff03cccf
noncomputable def c816tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c816trl c816trr
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c816t⟩
theorem c816tll_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tll.values = true := by
  decide +kernel
theorem c816tlr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tlr.values = true := by
  decide +kernel
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c816tll c816tlr (by decide +kernel) c816tll_closed c816tlr_closed
theorem c816trl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816trl.values = true := by
  decide +kernel
theorem c816trr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816trr.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c816trl c816trr (by decide +kernel) c816trl_closed c816trr_closed
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 5845543207
noncomputable def c817tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3003f00cfc0330c000c003300000033000cf0033300
noncomputable def c817tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f310ccc733310fcc40c31cff000031cc0c73c31
noncomputable def c817tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209856) c817tll c817tlr
noncomputable def c817trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30338c33d33cf400f2300f40c3dcf3c733f1cffc4cc3d
noncomputable def c817trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0f30ccccf330c03cc03333338c3ce33f38cc33
noncomputable def c817tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c817trl c817trr
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209137) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c817t⟩
theorem c817tll_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tll.values = true := by
  decide +kernel
theorem c817tlr_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tlr.values = true := by
  decide +kernel
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209856) c817tll c817tlr (by decide +kernel) c817tll_closed c817tlr_closed
theorem c817trl_closed : every (GhostNGram.checkLocal c817M c817S 2) c817trl.values = true := by
  decide +kernel
theorem c817trr_closed : every (GhostNGram.checkLocal c817M c817S 2) c817trr.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 2) c817tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c817trl c817trr (by decide +kernel) c817trl_closed c817trr_closed
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 2) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209137) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 5880743207
noncomputable def c818tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf703dcfc4ff1ffc4c31f0c40310000c00c0c43f1
noncomputable def c818tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf20fc80f2c3c8cf2cff4ffd33f7cfd0ff7ffd
noncomputable def c818tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c818tll c818tlr
noncomputable def c818trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf033cff8ffefff8cfef3f80fe3fcbff2c3f83fe
noncomputable def c818trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfc03cc0ff03cccf
noncomputable def c818tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c818trl c818trr
noncomputable def c818t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c818tl c818tr
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c818t⟩
theorem c818tll_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tll.values = true := by
  decide +kernel
theorem c818tlr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tlr.values = true := by
  decide +kernel
theorem c818tl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c818tll c818tlr (by decide +kernel) c818tll_closed c818tlr_closed
theorem c818trl_closed : every (GhostNGram.checkLocal c818M c818S 1) c818trl.values = true := by
  decide +kernel
theorem c818trr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818trr.values = true := by
  decide +kernel
theorem c818tr_closed : every (GhostNGram.checkLocal c818M c818S 1) c818tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c818trl c818trr (by decide +kernel) c818trl_closed c818trr_closed
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c818tl c818tr (by decide +kernel) c818tl_closed c818tr_closed
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 5883943207
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c83f203cb0f233c8c3100f40310000c00c0c703d
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f303fc0fc3f80333fcbff203fb033
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 5826375267
noncomputable def c820tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5c13565f120ee5df156404c977c559017048057c4800017c544000038057c3800000000400ee580001004c960000400003d597c38
noncomputable def c820tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24b80af8aa500002be2a7400032f8a9d72e02be2a9400000022814c962be2150ee5b2f88544c96cbe215000062a2281
noncomputable def c820tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1023690115156) c820tll c820tlr
noncomputable def c820trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24b800574e200000114e08000544538272e0015d38807762acbad92e0cbe2a940770002bad8264000aeb609962acbad
noncomputable def c820trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1704e2ac95f000f8a89c5e0995f155b35c12000a57c0775f1558b92e1565d388077000058b8264000162c0038002717
noncomputable def c820tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1973627221218) c820trl c820trr
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1973590919845) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x32f815f1565c02bdf15c5598a880010000), (unpackWindows 9 3 5 0x413292e0e5c0077264b3b96b8240038000), c820t⟩
theorem c820tll_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tll.values = true := by
  decide +kernel
theorem c820tlr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tlr.values = true := by
  decide +kernel
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1023690115156) c820tll c820tlr (by decide +kernel) c820tll_closed c820tlr_closed
theorem c820trl_closed : every (GhostNGram.checkLocal c820M c820S 2) c820trl.values = true := by
  decide +kernel
theorem c820trr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820trr.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 2) c820tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1973627221218) c820trl c820trr (by decide +kernel) c820trl_closed c820trr_closed
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 2) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1973590919845) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 5826375287
noncomputable def c821tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc73cc0cc033330ccc3000cc00000330000c3003cc0
noncomputable def c821tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3cc0f3333cc300f003c80cf2300f4033d30cf4c033
noncomputable def c821t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c821tl c821tr
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c821t⟩
theorem c821tl_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tl.values = true := by
  decide +kernel
theorem c821tr_closed : every (GhostNGram.checkLocal c821M c821S 2) c821tr.values = true := by
  decide +kernel
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 2) c821t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c821tl c821tr (by decide +kernel) c821tl_closed c821tr_closed
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 5826375327
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccc30cc0ccf030c00c0f3033cc0cc03330c00030030c0cf00000000c0033000ccc000cc0
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3c300f0f03cc0f3330ccc333333cc0cf230cf400f2330f40331000f4c03d00cf4c033
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 2) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 2) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 5826375347
noncomputable def c823tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc40331cf0333cc0cc033330c0330030c0cc3033c00000033000ccc003cc0
noncomputable def c823tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0f0cc3cccf330cccc0f30c03c0cf2300ccc33d330f4033d003c8cc33
noncomputable def c823t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c823tl c823tr
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c823t⟩
theorem c823tl_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tl.values = true := by
  decide +kernel
theorem c823tr_closed : every (GhostNGram.checkLocal c823M c823S 2) c823tr.values = true := by
  decide +kernel
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 2) c823t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c823tl c823tr (by decide +kernel) c823tl_closed c823tr_closed
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 5826375427
noncomputable def c824tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf300f0c00330030c00000330003c00330c0
noncomputable def c824tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f000fc303f0333c3f300303ccc0f3333c
noncomputable def c824tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212160) c824tll c824tlr
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc3cccf30c03cc033003c80cf2303cc333d00cf4c33d0c0f4003100cc4c03dcc0f7333d
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52476) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c824t⟩
theorem c824tll_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tll.values = true := by
  decide +kernel
theorem c824tlr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tlr.values = true := by
  decide +kernel
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212160) c824tll c824tlr (by decide +kernel) c824tll_closed c824tlr_closed
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 2) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52476) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 5826375487
noncomputable def c825tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3333ccc0f3f03c3f3003cc0cf303fcc0fc30330c03c303f0000000330000c3000cc0
noncomputable def c825tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc4c03dff3f33cfc3f3f00031f33f00cfc333f0f0fc0c3f330fcfc3f03cfc
noncomputable def c825tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258876) c825tll c825tlr
noncomputable def c825trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f033f00ccf033033cbf33d003c8c033cccf7c33d0ccf4033d3c0f7f03d30cf4f33d
noncomputable def c825trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cc3ff30f0cc3cf00ffc03f330fff3cfccf33f3cff0f3f03ccf0f3333cc300f
noncomputable def c825tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49395) c825trl c825trr
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c825t⟩
theorem c825tll_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tll.values = true := by
  decide +kernel
theorem c825tlr_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tlr.values = true := by
  decide +kernel
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258876) c825tll c825tlr (by decide +kernel) c825tll_closed c825tlr_closed
theorem c825trl_closed : every (GhostNGram.checkLocal c825M c825S 2) c825trl.values = true := by
  decide +kernel
theorem c825trr_closed : every (GhostNGram.checkLocal c825M c825S 2) c825trr.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 2) c825tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49395) c825trl c825trr (by decide +kernel) c825trl_closed c825trr_closed
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 2) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 5826375527
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ff0c3fcccff0ccfc303f330fccf3f3333c0ff03303c033000000cc00030c00cf033f3c
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f0c03c330f30fccc0f3333cccff3033c80f3d003c8c03d000c4033100cf4c033
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 2) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 5826375547
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300f4003100cc733fccc3f33cfccfff3333c0ff03303c033000000cc00030c00cf033f3c
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f0c03c330f30fccc0f3333cccff3033c8cffd003c8ccfd03cf4c0fd30ff4c033
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 829) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 2) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 829) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 5826375587
noncomputable def c828tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x154500029a500016888a040000a7689ddb120009f30ec48a767c4a2920009f300000002281db28014eca28aa0053b283b28014eca0ec48000100000000004028a4800010000013b444000038053b30
noncomputable def c828tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf3b676c807dced9db23b293b676a80004445382a2a93b676ab6ca4ed9daaded829db344fb60a76cd1a6d829db3459450a76cd101d8000a6955450a76cd101d829db3440000045382
noncomputable def c828tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1736508975525) c828tll c828tlr
noncomputable def c828trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3ed8013e89e9b6004fa275514013e89c0038002617000f688985d945004fa2701d8000122d545000048b6514000122e9bdced9db265373b676c8fbdced9db2def73b676c80764ed148b
noncomputable def c828trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xa6f629d999f7bd8a76667653629d999c07d8a76667553629d999cfbd8a76667a6d8014d36d94500534db3ed8014d36f6ca000253f01d93b3e89e8aa000253f3b2829d94ff7b600534db
noncomputable def c828tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3828426799655) c828trl c828trr
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1463995440562) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x53b00539da368880010000), (unpackWindows 17 3 5 0x6f7ba6f67ded94daa9b01f7b650eca5154ded94db0fb600ec6514aa280038000), c828t⟩
theorem c828tll_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tll.values = true := by
  decide +kernel
theorem c828tlr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tlr.values = true := by
  decide +kernel
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1736508975525) c828tll c828tlr (by decide +kernel) c828tll_closed c828tlr_closed
theorem c828trl_closed : every (GhostNGram.checkLocal c828M c828S 2) c828trl.values = true := by
  decide +kernel
theorem c828trr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828trr.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3828426799655) c828trl c828trr (by decide +kernel) c828trl_closed c828trr_closed
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 2) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1463995440562) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
