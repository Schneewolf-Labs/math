import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c684M : Machine 4 := unpackMachine4 17070725397
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc0300fc0f130cbc0c00c0c0cf0c7c32
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 17070885397
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0fcc3ef00c03f03c4c3200c0c0cf033c32
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 17071045397
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30fbc0303c40303030c32
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 17071365397
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf30c03f0c0cf3ef00ff033cc80f130c8f0c00c0c0c0330c3e
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 17071685397
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff00ccfef3f803f30f8c32f0cbc0c00c0c0c03c40fe
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 17071845397
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffc0300fcc3200c0c0c03c4c3e
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 18348805397
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f000cc03f00c0f100c000c3030c3e
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 20908805397
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80f10fc4f0c00c00f03030ccc
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffc3f0cffcc333fbc03fc0c03f
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 22188805397
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf00c03f03c40303030c3e
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 23468965397
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30f8003f00c0f100c000c30300c2
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 23469285397
noncomputable def c694t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0300fcc3e000cc0303c40c200c000c303003e
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c694t⟩
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  decide +kernel
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 23469445397
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30fbc0303c403030300c2
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 23469765397
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c03f3cfbc03fc0c0f10308c0c00c03303c30c3e
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 23470085397
noncomputable def c697t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc300ffc0330f8f3efc0c0020c08f0c00c0c0c03c40c2
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c697t⟩
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  decide +kernel
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 23470245397
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c03ff00c303fc0c0c230f8f0c00c0c0c03c4f3e
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 23470565397
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30fbc0303c403030300f2
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 23470885397
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30fbc0303c403030300f2
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 23471045397
noncomputable def c701t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03fbc0300fc0f200c0c0c03c4c3e
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c701t⟩
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  decide +kernel
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 23471365397
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3fffff00fcffef00fc3f30f83f103c8c0c00c03f003c4cfe
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 23471525397
noncomputable def c703t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccfef00c03f0fc40f200c0c0c03c4c3e
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c703t⟩
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  decide +kernel
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 23471685397
noncomputable def c704t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc3ef00c0f200c0c0c03c43f2
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c704t⟩
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  decide +kernel
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 23471845397
noncomputable def c705t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff0c03ff30fc03fc0c3c330f80f103c8c0c00c03303c30f3e
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c705t⟩
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  decide +kernel
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 24748805397
noncomputable def c706t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf30c03ff00ff03030c0f130f8c0c00c03303c30f3e
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c706t⟩
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  decide +kernel
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 428853437
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0ff0ffc0c3cfcc0cf000c3c300cc3cf0
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc33f34c3e03c4ccd0f34f3e
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 429181437
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1303c73c313f0c7fc31cc0f00c31000c0f0300c0f03c31
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3303e3c00cf302fcc08303e0c33730cd00c34c30df0c343302
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246001) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 2) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 2) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246001) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 429341437
noncomputable def c709tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c31330c7303cf00f0303c030c4003cc00f33030000c030303c0c0c03c
noncomputable def c709tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f331003c73331f0cc433313ccc40331c0cc4fc310f0c73c31ff0c4c331
noncomputable def c709tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248881) c709tll c709tlr
noncomputable def c709trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333023cc0b30cdf033430cd0cc0800cdc0334c30d00c37030df0c34c0cd
noncomputable def c709trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330033c00c303e300fbc03e0c00cf0c2fc30830c23030bc0c2cc30b003e
noncomputable def c709tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258818) c709trl c709trr
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c709t⟩
theorem c709tll_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tll.values = true := by
  decide +kernel
theorem c709tlr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tlr.values = true := by
  decide +kernel
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248881) c709tll c709tlr (by decide +kernel) c709tll_closed c709tlr_closed
theorem c709trl_closed : every (GhostNGram.checkLocal c709M c709S 2) c709trl.values = true := by
  decide +kernel
theorem c709trr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709trr.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 2) c709tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258818) c709trl c709trr (by decide +kernel) c709trl_closed c709trr_closed
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 2) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 430781437
noncomputable def c710tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2ea6150000a649854000000328100017530a04000324c281000a001aa90b178006aa40000000060005a8000b988bea0002e61f178006aa4
noncomputable def c710tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xb17dd4c9457c5f7532514058c99263d8be326498f4002dd4c9458be20ba98f4058a99263d0162005dea62f880177a901620ba98f62f8a99263d
noncomputable def c710tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 77145621) c710tll c710tlr
noncomputable def c710trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2800048e000a0baa2c800280175552c5e005d555f1780175558be37531f24058b24c7c92c5ec932515f17b24c94501637531f262f8b24c7c9
noncomputable def c710trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5480003038bd20000c0df17c9928b22c5e0001379f1780004de7c5ea64a2c8002c9928b27c5e0baa2c8002a9928b22c5ea64a2c8b17c9928b2
noncomputable def c710tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 762225535154) c710trl c710trr
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723831109) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x5e4c92992649975301750000), (unpackWindows 6 3 5 0x22f880b17c5e58bc0028000), c710t⟩
theorem c710tll_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tll.values = true := by
  decide +kernel
theorem c710tlr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tlr.values = true := by
  decide +kernel
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 77145621) c710tll c710tlr (by decide +kernel) c710tll_closed c710tlr_closed
theorem c710trl_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trl.values = true := by
  decide +kernel
theorem c710trr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710trr.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 2) c710tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 762225535154) c710trl c710trr (by decide +kernel) c710trl_closed c710trr_closed
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 2) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723831109) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 430941437
noncomputable def c711tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xa841854000421061500015530a04000420c28100000aa9854af780069a47bde001a691ef98000a98000000006000598000a98000a001a6900000003281
noncomputable def c711tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb08420f4057c21083d015ea8420f4af7aa1083d7bdea8420f4af7d55083d7bdf55420f4002d55083d2bde0aaa0f5ef782aa83d015f55420f4002aa1083d
noncomputable def c711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23490897981) c711tll c711tlr
noncomputable def c711trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2bde0aa9f09ef782aa7c2000a0aa9ec8002aa107b2000b0841ec8002800048e015e0055ea8af7801554d7bdf08420f4002801554d7bde0055535ef780157aa
noncomputable def c711trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1520000c0def480003037bdf0841f08af780004d67bde0001359ef7aa107c2015f0841f08057aa107c22bdf5541f09ef7d5507c22bdea841f08af7c2107c2
noncomputable def c711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23577561026) c711trl c711trr
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753701816381) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xac210542155401550000), (unpackWindows 5 3 5 0x3def2bde02bc0028000), c711t⟩
theorem c711tll_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tll.values = true := by
  decide +kernel
theorem c711tlr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tlr.values = true := by
  decide +kernel
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23490897981) c711tll c711tlr (by decide +kernel) c711tll_closed c711tlr_closed
theorem c711trl_closed : every (GhostNGram.checkLocal c711M c711S 2) c711trl.values = true := by
  decide +kernel
theorem c711trr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711trr.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 2) c711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23577561026) c711trl c711trr (by decide +kernel) c711trl_closed c711trr_closed
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 2) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753701816381) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 431101437
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc34f3c00c40f1f3c3ff000c3c30fcc0c3c
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc3f00ff03f30cc3e3f34c323cc8f3e
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 429509437
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1333433cffc0c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfc3ff0fcc3030ccc30f0cf3ef00cc3e3f343020cfbf03
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 429829437
noncomputable def c714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4ccd30f033c3cf3cf03fc3f3000c3c3033c3ff0
noncomputable def c714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0ff03330fcc30cf8f3e3f3430230fbc03
noncomputable def c714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c714tl c714tr
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c714t⟩
theorem c714tl_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tl.values = true := by
  decide +kernel
theorem c714tr_closed : every (GhostNGram.checkLocal c714M c714S 1) c714tr.values = true := by
  decide +kernel
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c714tl c714tr (by decide +kernel) c714tl_closed c714tr_closed
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 430309437
noncomputable def c715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4ccd30f033c3cf3cf03fc3f3000c3c3033c3ff0
noncomputable def c715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3fc0ccc3f30cf3e000cc3e3f343020cfbc03
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c715t⟩
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tl.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 1) c715tr.values = true := by
  decide +kernel
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 1) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 431589437
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c4ccd30f033c3cf3cf03fc3f3000c3c3033c3ff0
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0ff03330fcc30cf8f3e3f3433230fbc03
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 431749437
noncomputable def c717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccd0f34f3c30f033c03c7cf03fc3f3000c3c3033c3ff0
noncomputable def c717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3fc0ccc3f30c33e3cf83f20cc80f230fbc03
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c717t⟩
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tl.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 1) c717tr.values = true := by
  decide +kernel
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 1) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 431909437
noncomputable def c718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1333433cffc0c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f0ffc3030ccc3f30cf3ef00cc3e3f343320cfbf03
noncomputable def c718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c718tl c718tr
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c718t⟩
theorem c718tl_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tl.values = true := by
  decide +kernel
theorem c718tr_closed : every (GhostNGram.checkLocal c718M c718S 1) c718tr.values = true := by
  decide +kernel
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c718tl c718tr (by decide +kernel) c718tl_closed c718tr_closed
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 2988877437
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cc3ef00c0f100c3c3030f0ccd
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 15788877437
noncomputable def c720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3ff0fbccd30fbc03f3c40f133c4c3c00c3c30f0f0ccd
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c720t⟩
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 1) c720t.values = true := by
  decide +kernel
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 428933437
noncomputable def c721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc0333f7ffc03c7cfd0ff0cfcf3f0c3c00c3c30f0f0ffc
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c721t⟩
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  decide +kernel
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 2988941437
noncomputable def c722tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb3a35f98bd2ce80db62f7b3a036d8bd0000d7e5e540003f2f28100000db5e5400065f97950000000ca04b3e8006bccecfa001af327db8000d980000000060005b8000d98000a001aeb00006daf281
noncomputable def c722tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x166fcc7b467d9bf31ed10167b6c7b440598009ed19f660027b467d9edb1ed12cfafcbf337b3eedafccd000afcbf334002edafccd2ce997e62f7b3a65f98bd2cfbb6bf337b3ebf2fccd
noncomputable def c722tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4070074980541) c722tll c722tlr
noncomputable def c722trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2b5f99beecfa0002698002836d9be000a0001638059e5f97f59f6797e5fd4b3e80009a60166d7e5fd4059836d7f59f660db5fd4b3a00004ed2cfa006db77b3e801b6ddece800013b67d9b5f97f5
noncomputable def c722trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x166fcbe99e7d9bf2fa670167b6be99c059801ba379f66006e8de7d9edafa6701560000c0cb3ee5f99c6ecfb97e6718b3eb5f99c62cfa0db671bb3e836d9c6ecfad7e671a7d98000303
noncomputable def c722tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 778017214) c722trl c722trr
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671200989) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x6f2fcb5f97e5fb6bc1b68000), (unpackWindows 6 3 5 0x3b3e967d9f6602cc0028000), c722t⟩
theorem c722tll_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tll.values = true := by
  decide +kernel
theorem c722tlr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tlr.values = true := by
  decide +kernel
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4070074980541) c722tll c722tlr (by decide +kernel) c722tll_closed c722tlr_closed
theorem c722trl_closed : every (GhostNGram.checkLocal c722M c722S 2) c722trl.values = true := by
  decide +kernel
theorem c722trr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722trr.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 2) c722tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 778017214) c722trl c722trr (by decide +kernel) c722trl_closed c722trr_closed
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 2) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671200989) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 15788941437
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff4f3fd3c3f7f0fd00ff40ff1fc0f4303c000c0f030003c430fd
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ffe3c00cf0ffffff4303e03ff43ffd3fff433fe
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 17068941437
noncomputable def c724tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2eb6950000bcd5a540000003281000175b4a0400066ad281000a001a690af880069a4000000006000598000b987c660002e622f880069a4
noncomputable def c724tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f17af35cc5015f5cd731405782ebcc57c5e0baf314057af35cc5000b9ae6af4af8e6b9abd000b75e6af4af8dd79abd8be375e6af62f8e6b9abd
noncomputable def c724tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 91444885) c724tll c724tlr
noncomputable def c724trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaf882eb7e68be20badf98002d7357b62be2000137a2f880004de000a000123800282eb7b6000a005d734af880175cd8be2005d734002af357b6
noncomputable def c724trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x57e6b98d77c5f9ae635df1780178af015f75e635df17dd798d701520000c0df1480003038be2bcd5f98af8d7357e68be35cd5f9805780178af
noncomputable def c724tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753950480358) c724trl c724trr
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136703458501) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19ae6ebc8017ae6abcd41758000), (unpackWindows 6 3 5 0x22f895f17c5e02bc0028000), c724t⟩
theorem c724tll_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tll.values = true := by
  decide +kernel
theorem c724tlr_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tlr.values = true := by
  decide +kernel
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 91444885) c724tll c724tlr (by decide +kernel) c724tll_closed c724tlr_closed
theorem c724trl_closed : every (GhostNGram.checkLocal c724M c724S 2) c724trl.values = true := by
  decide +kernel
theorem c724trr_closed : every (GhostNGram.checkLocal c724M c724S 2) c724trr.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 2) c724tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753950480358) c724trl c724trr (by decide +kernel) c724trl_closed c724trr_closed
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 2) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136703458501) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 5548949437
noncomputable def c725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f70f133c7cf130f3c3c00c3030f0c00f1
noncomputable def c725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc03c03cccf3ffbffef0f83fecff8003
noncomputable def c725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c725tl c725tr
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c725t⟩
theorem c725tl_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tl.values = true := by
  decide +kernel
theorem c725tr_closed : every (GhostNGram.checkLocal c725M c725S 1) c725tr.values = true := by
  decide +kernel
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c725tl c725tr (by decide +kernel) c725tl_closed c725tr_closed
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 11948949437
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff4f3c03c4cfdf3c3ff000c3c30fcc0c3c
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ffc30c3cccff00ff033cf83fe000fcc3
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 14508949437
noncomputable def c727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc03f3f40f133f4c3c00c3c30f0f0c3e
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c727t⟩
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 1) c727t.values = true := by
  decide +kernel
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 17068949437
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff00ccff3ffbc3e0ffbffef3f40f133f4c3c00c3c30f0f0c3e
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 1) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 18348949437
noncomputable def c729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfffff83fe3ffbc03f3f40f133f4c3c00c3c30f0f0c3e
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c729t⟩
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 1) c729t.values = true := by
  decide +kernel
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 20908949437
noncomputable def c730tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffcf3f03fc3ff3c3c00c3c3030f0cfc
noncomputable def c730tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffffbc0333fc3fe33f7cfd30f8ffe
noncomputable def c730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c730tl c730tr
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c730t⟩
theorem c730tl_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tl.values = true := by
  decide +kernel
theorem c730tr_closed : every (GhostNGram.checkLocal c730M c730S 1) c730tr.values = true := by
  decide +kernel
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c730tl c730tr (by decide +kernel) c730tl_closed c730tr_closed
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 23468949437
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcff30f83fef00c0f100c3c3030f0cfd
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 24748949437
noncomputable def c732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff4c3c3cf00f1fcc3cf000c3c300cc3ff0
noncomputable def c732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffffc333fc3fffc0fcc33cf83fef00c3c3
noncomputable def c732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c732tl c732tr
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c732t⟩
theorem c732tl_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tl.values = true := by
  decide +kernel
theorem c732tr_closed : every (GhostNGram.checkLocal c732M c732S 1) c732tr.values = true := by
  decide +kernel
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c732tl c732tr (by decide +kernel) c732tl_closed c732tr_closed
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 2988957437
noncomputable def c733tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4c3c3cf00f1fcc3cf000c3c300cc3ff0
noncomputable def c733tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fcc30f0ffc33cfbc030ff4ffd30fbf03
noncomputable def c733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c733tl c733tr
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c733t⟩
theorem c733tl_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tl.values = true := by
  decide +kernel
theorem c733tr_closed : every (GhostNGram.checkLocal c733M c733S 1) c733tr.values = true := by
  decide +kernel
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c733tl c733tr (by decide +kernel) c733tl_closed c733tr_closed
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 15788957437
noncomputable def c734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcc3ef00c0f100c3c3030f0cfd
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c734t⟩
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 1) c734t.values = true := by
  decide +kernel
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 429493457
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f031003c7f33c0ccf0f33c3c0c4f03cfc0f3f030000c0f0300c0f0033c
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c00ff0033c0fbf03ef000ff0cdfc00830cd3c3c7f0f13c334303e
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 2) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 2) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 429509457
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c430f13c3c7f031fccf0f031003c4333cfc0f0033c0c0f000303c0c3f0303c0f0f33c
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc30c30c33c30cf003fccfbc003fc00c333efc0f8033e0c0f8f0cdfc337f0023c0f8f33e
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 2) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 2) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 429573457
noncomputable def c737tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcff033fc3cff0303c000c0f030fc0c003fc
noncomputable def c737tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c00c303ef000ff0fd003c430fd3c3f7f002
noncomputable def c737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c737tl c737tr
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xfcf0c0), c737t⟩
theorem c737tl_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tl.values = true := by
  decide +kernel
theorem c737tr_closed : every (GhostNGram.checkLocal c737M c737S 2) c737tr.values = true := by
  decide +kernel
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 2) c737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c737tl c737tr (by decide +kernel) c737tl_closed c737tr_closed
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 429973457
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc033037c0df008c31f0c4c3c00c003cf0f00f1
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 430053457
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef00fc3d03c4c3df008cfcf3f3c3c00c0c3c03f3c31
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 4270245457
noncomputable def c740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0f300fc0230fbc0303c4c31f0c4c3c00c003cf0f3002
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c740t⟩
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  decide +kernel
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 8110245457
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0ff008c3ef00cc31f0c4c3c00c003cf0f00f1
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 10670245457
noncomputable def c742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0ff0f803e30f8c0303c4c31f0c4c3c00c003cf0f3c02
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c742t⟩
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  decide +kernel
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 11950245457
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f000fc03003c0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 23470245457
noncomputable def c744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ff0ffcfe03f8cfef00c0f1f00bc3c00c0c3cf0c4c3e
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c744t⟩
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  decide +kernel
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 24750245457
noncomputable def c745tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1fcf3c31fcc7c3c00c033030f0f3c
noncomputable def c745tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcc2ffc7c02fc0bfc2
noncomputable def c745tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c745tll c745tlr
noncomputable def c745trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc3c3ff0ff03f3fbffef00fcc3
noncomputable def c745trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3cfff3f03ffcff
noncomputable def c745tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15423) c745trl c745trr
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c745t⟩
theorem c745tll_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tll.values = true := by
  decide +kernel
theorem c745tlr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tlr.values = true := by
  decide +kernel
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c745tll c745tlr (by decide +kernel) c745tll_closed c745tlr_closed
theorem c745trl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745trl.values = true := by
  decide +kernel
theorem c745trr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745trr.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15423) c745trl c745trr (by decide +kernel) c745trl_closed c745trr_closed
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 430613457
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c3c3030f033c
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc3ef0fbccd33c7cf13337c32
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 430621457
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3a34715000118d1c54000468e2810000000ca04000398e28100014731c54059d1d18d00166e8c63400028008bac00000000602f93800018001663a3a2c0059c6318d0
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb18d26e80558000403000a0001638002d1cc9ba000ae8d26e80028e8e65d016e01d1d94002ba31a4d016e0003284002d1d1a4d000b18c6934b7c8000382
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 789334473245) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x231a3a3400e918c5d18d1d11d1d47300018000), (unpackWindows 4 3 5 0x2df202dc0028000), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 2) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 2) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 789334473245) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 430629457
noncomputable def c748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c7f3cf0c40f1f0f033c00c3c3030f0f3c
noncomputable def c748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3ef00ccc3f0f833ef337c3230f8f3e
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c748t⟩
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tl.values = true := by
  decide +kernel
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 1) c748tr.values = true := by
  decide +kernel
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 430693457
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc03f3f40f133f7c32fff03fc3ff0c3c00c3c30f0f3c31
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 431573457
noncomputable def c750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0fbccdf3c4ccdf0c80f1fcf3c310cf003030f3c3c3cf0cf1
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c750t⟩
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  decide +kernel
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 431589457
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c3103c4cf10cf0f3c00c0c3cf0f3f3c
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff3ef00ccc3f0f833ef337c3230f8f3e
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 431653457
noncomputable def c752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3ef00fcfd03c4cfdf0c8ffcfff3c3c00c0c3c0ff3c31
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c752t⟩
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  decide +kernel
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 11951685457
noncomputable def c753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff00fcfe000c00f30f80f1f0cbc3c00c0c3cf0c4cfe
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c753t⟩
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  decide +kernel
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 24751685457
noncomputable def c754tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7f3cf0c7c3c00c033030f0f3c
noncomputable def c754tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbff230fbf32f3c7ff1f0cbcf2
noncomputable def c754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c754tll c754tlr
noncomputable def c754trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03fc0cffefcf8cfef3fbffe
noncomputable def c754trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccffff0fc3ffcffcff
noncomputable def c754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 963) c754trl c754trr
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c754t⟩
theorem c754tll_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tll.values = true := by
  decide +kernel
theorem c754tlr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tlr.values = true := by
  decide +kernel
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c754tll c754tlr (by decide +kernel) c754tll_closed c754tlr_closed
theorem c754trl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754trl.values = true := by
  decide +kernel
theorem c754trr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754trr.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 963) c754trl c754trr (by decide +kernel) c754trl_closed c754trr_closed
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 5551845457
noncomputable def c755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c7c3c00c303030f3c31
noncomputable def c755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333c003f0c8c3ef0fbc03
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c755t⟩
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  decide +kernel
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 8111845457
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc03333cc3ef3c7c32f0f80f1fcf3c310cf003030f3c3c3cf0cf1
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 10671845457
noncomputable def c757tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c3103c4cf10cf0f3c00c0c3cf0f3f3c
noncomputable def c757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ccc3f30cccf3cfbf3e30fbc3e0cfbc03
noncomputable def c757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c757tl c757tr
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c757t⟩
theorem c757tl_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tl.values = true := by
  decide +kernel
theorem c757tr_closed : every (GhostNGram.checkLocal c757M c757S 1) c757tr.values = true := by
  decide +kernel
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c757tl c757tr (by decide +kernel) c757tl_closed c757tr_closed
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 11951845457
noncomputable def c758tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4f3c00c0c3cf0f3f3c
noncomputable def c758tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf8c3ef0fbcf2ffc7c32fccbff2
noncomputable def c758tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c758tll c758tlr
noncomputable def c758trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3ff0fc03f3fbffe000ff03
noncomputable def c758trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3ff0ff03c30f3c3cccf
noncomputable def c758tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3087) c758trl c758trr
noncomputable def c758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c758tl c758tr
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c758t⟩
theorem c758tll_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tll.values = true := by
  decide +kernel
theorem c758tlr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tlr.values = true := by
  decide +kernel
theorem c758tl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c758tll c758tlr (by decide +kernel) c758tll_closed c758tlr_closed
theorem c758trl_closed : every (GhostNGram.checkLocal c758M c758S 1) c758trl.values = true := by
  decide +kernel
theorem c758trr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758trr.values = true := by
  decide +kernel
theorem c758tr_closed : every (GhostNGram.checkLocal c758M c758S 1) c758tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3087) c758trl c758trr (by decide +kernel) c758trl_closed c758trr_closed
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c758tl c758tr (by decide +kernel) c758tl_closed c758tr_closed
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 23471845457
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffe0ff8ffef00c0f1f0cbc3c00c0c3cf0c4c3e
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 24751845457
noncomputable def c760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fbcf2ffcbc32f3c7ff1fccbf31fcf3c31f0f00300cc0c3c3cf00f1
noncomputable def c760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fff3ff3fc3c3fc0fcc3fff8f3efcfbcfef00ffc3
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c760t⟩
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tl.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 1) c760tr.values = true := by
  decide +kernel
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 429973477
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cc02f008c3e03c400d00c003c30f0c0d
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 430053477
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0230f80f100c0c3c03f0c3d
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 4270245477
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f300cc3e000fc033008002c008c3c00c003c03c7c02
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 8110245477
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3ef00c00f03c4c0200c003c30f3c02
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 10670245477
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc0f300cc3e000fc03f0080023008c3c00c003c03c403e
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 11950245477
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f000fc03003fc0200c0c3c03c4c3e
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 20910245477
noncomputable def c767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fcc3ef00c0f100c0c3c03f3c02
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c767t⟩
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 1) c767t.values = true := by
  decide +kernel
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 23470245477
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef00fc0200c0c3c03c4c3e
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 24750245477
noncomputable def c769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc2f00bf02f308f3c00c033030f00f1
noncomputable def c769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffff0cc3f3cffcc33cfbc03fc0c3c3
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c769t⟩
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tl.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 1) c769tr.values = true := by
  decide +kernel
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 430613477
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03f3c8c3ef0c8ccdf334cf2fcf033c3cf0c3c00c3c30f0f00f1
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 430621477
noncomputable def c771tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c0fcf03fcc3ff303c3c3fc303ccc3f030000c0f0303f0c3f330
noncomputable def c771tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0d00c340031030c400f1fffc0303c3cfc3f3f03ffc03c3c
noncomputable def c771tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c771tll c771tlr
noncomputable def c771trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c8f0323cf343fcd3ff343ccd3f33430cd03c343f0d3c33433cd
noncomputable def c771trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3033fc0c3c3e3c00cfc030fcc8ff323f0c833323ccc8303e
noncomputable def c771tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15410) c771trl c771trr
noncomputable def c771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13069) c771tl c771tr
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c771t⟩
theorem c771tll_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tll.values = true := by
  decide +kernel
theorem c771tlr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tlr.values = true := by
  decide +kernel
theorem c771tl_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c771tll c771tlr (by decide +kernel) c771tll_closed c771tlr_closed
theorem c771trl_closed : every (GhostNGram.checkLocal c771M c771S 2) c771trl.values = true := by
  decide +kernel
theorem c771trr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771trr.values = true := by
  decide +kernel
theorem c771tr_closed : every (GhostNGram.checkLocal c771M c771S 2) c771tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15410) c771trl c771trr (by decide +kernel) c771trl_closed c771trr_closed
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 2) c771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13069) c771tl c771tr (by decide +kernel) c771tl_closed c771tr_closed
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 430629477
noncomputable def c772tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337f3c03c4ccdf0f033c00c3c3030f0f3c
noncomputable def c772tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc3fcfbc03330c33e33cbcf230f8f3e
noncomputable def c772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c772tl c772tr
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c772t⟩
theorem c772tl_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tl.values = true := by
  decide +kernel
theorem c772tr_closed : every (GhostNGram.checkLocal c772M c772S 1) c772tr.values = true := by
  decide +kernel
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c772tl c772tr (by decide +kernel) c772tl_closed c772tr_closed
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 431573477
noncomputable def c773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8ccd0f34fcd0cf0f3c00c033030f00f1
noncomputable def c773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0fc03fc0fcc3ffc8c3e33cbcf23fc8f3e
noncomputable def c773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c773tl c773tr
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c773t⟩
theorem c773tl_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tl.values = true := by
  decide +kernel
theorem c773tr_closed : every (GhostNGram.checkLocal c773M c773S 1) c773tr.values = true := by
  decide +kernel
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c773tl c773tr (by decide +kernel) c773tl_closed c773tr_closed
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 431589477
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc8cf23f37c320cc80f1333433c00c0c3c3cf03cd
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfc3ff0ff03330fcc30cf8f3e3fcbff230fbc03
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 1) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 1) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 11951685477
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c003f00c00ff0c8c3e00c0c3c03c4cfe
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 1) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 24751685477
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf8cfef3cbff230f80f1f0c8c3c00c03303cf3f32
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffffc3f0ffcc3f00ff030f0ff3f
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 1) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 5551845477
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33f00f333c00330fbc3ef00fcf1c3c4cf1f0f0030c0c0c3c03c7c32
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 8111845477
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbc32fcc8cf20cf0f3c00c033030f00f1
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ffc3333c3cff00ff03ffc8c3e3cfbcc3
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 10671845477
noncomputable def c779tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff2ffc8cf20ccbf32f3c8f3c03c4c3c00c03300cf3c32
noncomputable def c779tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf3f0ffc3333c0c3330fc030cf8f3efc0fcc3
noncomputable def c779t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c779tl c779tr
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c779t⟩
theorem c779tl_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tl.values = true := by
  decide +kernel
theorem c779tr_closed : every (GhostNGram.checkLocal c779M c779S 1) c779tr.values = true := by
  decide +kernel
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c779tl c779tr (by decide +kernel) c779tl_closed c779tr_closed
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 11951845477
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3efccbcf2ffc80f100c0c3c3cf3c32
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c30f333fcc3000fc03fc0ffc3
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 1) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 20911845477
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c0c3cf0f3cfc
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfe30fbc3e33fbc03
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 1) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 1) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 23471845477
noncomputable def c782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef00fc3200c0c3c03c4c3e
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c782t⟩
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  decide +kernel
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 24751845477
noncomputable def c783tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff2f0cbf32f3c8f3c00c033030f00f1
noncomputable def c783tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffff0ccff0fffcc33cfbc03fc0c3c3
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c783t⟩
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tl.values = true := by
  decide +kernel
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 1) c783tr.values = true := by
  decide +kernel
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 1) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 1708869537
noncomputable def c784tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc3fcf000fc3c3f0fc3c00cf0000c3c0303c3c0fcf0
noncomputable def c784tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3cf0f03cfc0f00f3cfffc3c03c03fc3cff03ffc0303c
noncomputable def c784tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259056) c784tlll c784tllr
noncomputable def c784tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f3f0fc033f3ccfcf03f030fc3fcf3ff3c003f0f0fc
noncomputable def c784tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fff00ffcf3ff03ffc0cff0f3fcff3f003fcf0ff3f3fc
noncomputable def c784tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64764) c784tlrl c784tlrr
noncomputable def c784tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16188) c784tll c784tlr
noncomputable def c784trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf37fff10cf34f3cd00fc40ff1003c4f0f1fc3c4fff1
noncomputable def c784trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f8ff3effcf830fefc0f80f3e3ff37ffcd0c0f83f3e
noncomputable def c784trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16333) c784trll c784trlr
noncomputable def c784trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff0cf3c3fcf0c3fc33c00ff003fcff83ffeffff833c3
noncomputable def c784trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3cf3cffcf3cffcffc33cfccf3c03cff0f3c33ffccf
noncomputable def c784trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262083) c784trrl c784trrr
noncomputable def c784tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c784trl c784trr
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xfcf0c0), c784t⟩
theorem c784tlll_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tlll.values = true := by
  decide +kernel
theorem c784tllr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tllr.values = true := by
  decide +kernel
theorem c784tll_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259056) c784tlll c784tllr (by decide +kernel) c784tlll_closed c784tllr_closed
theorem c784tlrl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tlrl.values = true := by
  decide +kernel
theorem c784tlrr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tlrr.values = true := by
  decide +kernel
theorem c784tlr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64764) c784tlrl c784tlrr (by decide +kernel) c784tlrl_closed c784tlrr_closed
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16188) c784tll c784tlr (by decide +kernel) c784tll_closed c784tlr_closed
theorem c784trll_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trll.values = true := by
  decide +kernel
theorem c784trlr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trlr.values = true := by
  decide +kernel
theorem c784trl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16333) c784trll c784trlr (by decide +kernel) c784trll_closed c784trlr_closed
theorem c784trrl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trrl.values = true := by
  decide +kernel
theorem c784trrr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trrr.values = true := by
  decide +kernel
theorem c784trr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262083) c784trrl c784trrr (by decide +kernel) c784trrl_closed c784trrr_closed
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c784trl c784trr (by decide +kernel) c784trl_closed c784trr_closed
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 2) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 2988813537
noncomputable def c785tlll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x610c0068e6400315ad8a8c0a263ab66500001ac52e3000155ad4648290c0068e6460800001e18001400622240000311161400000000600000088b060028800001e1800016c52e30
noncomputable def c785tllr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x3ea5ac596b84ea5ac596b84ea56c596b8792034782ac3ea56c596b80add6c596b83efa3ab5a944efa3ab5a9452ba2b58a8c6eb95ad8a8c00322b58a8c6eba2b58a8c352034782ac
noncomputable def c785tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5684752910988) c785tlll c785tllr
noncomputable def c785tlrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x529e2b546f81250347570c00162b546f86e7d5ad46f8529d5ad46f86e7e2b546f86ef16b93ae85269ab93ae80a4a3ab5acc3ea63ab4ac04ea63ab4ac052696b93ae86ef1ab93ae8
noncomputable def c785tlrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x4ef9ac56b2c00000030a010af9ac56b2c3ef96c56b2c4ef96c56b2c3ef9ac56b2c526a3c13b206ef23c13b2034ea2b5731434e95ad731478e95ad731478ea2b573140af96c56b2c
noncomputable def c785tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5686591706892) c785tlrl c785tlrr
noncomputable def c785tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 746699724472) c785tll c785tlr
noncomputable def c785trll : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x125000f868152c000f86810add6a35c7d3ea609d4e694ea609d4e690addaa35c7d125000640453ea5c9d4e690001aa3181500022970a0100016a3181500155b324254ea5c9d4e69
noncomputable def c785trlr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x5269ac574d56ef1ac574d552696c574d5526a3ab90b56ef23ab90b56ef16c574d5529d5a57ca56e7e2cb7ca54ea5aa35c9d4ea56a35c9d3ea5aa35c9d6e7d5a57ca5529e2cb7ca5
noncomputable def c785trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 4305010777245) c785trll c785trlr
noncomputable def c785trrl : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 13 0x6e7dab95276529dab952766e7d6b9527600156c56e5e0015ac56e5e529d6b95276001488b120e290c000323e52c0006411d0addc9d3ef10ade09d3ef10014000120e610c000323e
noncomputable def c785trrr : GhostNGram.LocalTree 4 := unpackTree4 2 7 4 12 0xadd5ad79170ade2b579174ea62b534e73ea434761074ea434761073ea55ad34e74ea55ad34e786640000c03529e3c152760a240000c030a24311282f3ea62b534e7
noncomputable def c785trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 7593028309622) c785trrl c785trrr
noncomputable def c785tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 5952470237) c785trl c785trr
noncomputable def c785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 7 92473857) c785tl c785tr
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 2 7 0x3476b156c58f05ab95ae62b556b63ab0c4488b0018000), (unpackWindows 14 2 7 0x610ca436ef02b752c13a93ea54a76e7d49a12502890014000), c785t⟩
theorem c785tlll_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tlll.values = true := by
  decide +kernel
theorem c785tllr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tllr.values = true := by
  decide +kernel
theorem c785tll_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5684752910988) c785tlll c785tllr (by decide +kernel) c785tlll_closed c785tllr_closed
theorem c785tlrl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tlrl.values = true := by
  decide +kernel
theorem c785tlrr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tlrr.values = true := by
  decide +kernel
theorem c785tlr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5686591706892) c785tlrl c785tlrr (by decide +kernel) c785tlrl_closed c785tlrr_closed
theorem c785tl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 746699724472) c785tll c785tlr (by decide +kernel) c785tll_closed c785tlr_closed
theorem c785trll_closed : every (GhostNGram.checkLocal c785M c785S 1) c785trll.values = true := by
  decide +kernel
theorem c785trlr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785trlr.values = true := by
  decide +kernel
theorem c785trl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 4305010777245) c785trll c785trlr (by decide +kernel) c785trll_closed c785trlr_closed
theorem c785trrl_closed : every (GhostNGram.checkLocal c785M c785S 1) c785trrl.values = true := by
  decide +kernel
theorem c785trrr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785trrr.values = true := by
  decide +kernel
theorem c785trr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 7593028309622) c785trrl c785trrr (by decide +kernel) c785trrl_closed c785trrr_closed
theorem c785tr_closed : every (GhostNGram.checkLocal c785M c785S 1) c785tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 5952470237) c785trl c785trr (by decide +kernel) c785trl_closed c785trr_closed
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 7 92473857) c785tl c785tr (by decide +kernel) c785tl_closed c785tr_closed
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 2988837537
noncomputable def c786tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb49be690a9bd26f9a42a6ef9be692e9bbe6f9a462aef9be6900004df3794000a001a6900003e6f180000000006000001a6f1800000034de50002be6f9a4
noncomputable def c786tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2a5800522a2e9600148a82a5949be2a2e96526f8a8629949be2a0a963e6f8a8ba58f9be2a2e9b80149a462af49be690a9b80149a462ae00526918a63e6f8a8
noncomputable def c786tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3202924083620) c786tlll c786tllr
noncomputable def c786tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xca040004de328155d20a4df712c502937dc53140a4df714c54df37dc01520a4df71574cdf37dc015337cdf71374cdf37dc4b1537cdf7137482937dc
noncomputable def c786tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xa96000654dba5800195355748291bb14b140a46ec54c50291bb1531537c6ec40548291bb14dd337c6ec5574cdf1bb14b1537c6ec53748291bb1
noncomputable def c786tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22764526513) c786tlrl c786tlrr
noncomputable def c786tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693827811496) c786tll c786tlr
noncomputable def c786trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xba5800515358a6001454dba5949bd5358a6526f54d2a580051536e963e6f54d6298f9bd5358a61a6f54d2a5869bd536e961a6f54d2a58f9bd534a96526f54d
noncomputable def c786trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xba6f49bd3198abd26f4c6ba6ef9bd3198abbe6f4c62a6f49bd31ae9b9a6f4c662ae69bd318002d26f48e000a69bd238002be6f48e2a6e69bd318a9bbe6f4c6
noncomputable def c786trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c786trll c786trlr
noncomputable def c786trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15337cd8fd374cdf363f55d2034d8fd2c500d363f5314034d8fd4c50000a1b0152034d8fc0548000303ba6e00513198ab80144c64b14000286d37480d363f
noncomputable def c786trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x12c50000a535314000294d4c5029363f4dd2000294d5748000a534dd20a4d8fd574829363f4b1537cd8fd4c54df363f01520a4d8fd2c5029363f
noncomputable def c786trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1474463479359) c786trrl c786trrr
noncomputable def c786tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728936563910) c786trl c786trr
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1693827753293) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x14052737cc069d26f7cde69bc0030000), (unpackWindows 13 3 5 0x3157ba6e54dd8a65d2c2a58a6292c52ae94dd202a40028000), c786t⟩
theorem c786tlll_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlll.values = true := by
  decide +kernel
theorem c786tllr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tllr.values = true := by
  decide +kernel
theorem c786tll_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3202924083620) c786tlll c786tllr (by decide +kernel) c786tlll_closed c786tllr_closed
theorem c786tlrl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlrl.values = true := by
  decide +kernel
theorem c786tlrr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlrr.values = true := by
  decide +kernel
theorem c786tlr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22764526513) c786tlrl c786tlrr (by decide +kernel) c786tlrl_closed c786tlrr_closed
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693827811496) c786tll c786tlr (by decide +kernel) c786tll_closed c786tlr_closed
theorem c786trll_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trll.values = true := by
  decide +kernel
theorem c786trlr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trlr.values = true := by
  decide +kernel
theorem c786trl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c786trll c786trlr (by decide +kernel) c786trll_closed c786trlr_closed
theorem c786trrl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trrl.values = true := by
  decide +kernel
theorem c786trrr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trrr.values = true := by
  decide +kernel
theorem c786trr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1474463479359) c786trrl c786trrr (by decide +kernel) c786trrl_closed c786trrr_closed
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728936563910) c786trl c786trr (by decide +kernel) c786trl_closed c786trr_closed
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 2) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1693827753293) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
