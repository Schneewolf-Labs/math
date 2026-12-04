import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part186
noncomputable def c651M : Machine 4 := unpackMachine4 147623397
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc433f13cfc43cf13c3c40cf13f3c400f100cc40f3103c30003003cc0030c3c0c430f1
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0303f383fce00f3803c20c33833ce033f43f3d003f4333d0c0f4033d03cf40cc2
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 2) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 211623397
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c030200f0830ce003c4303d000c0030c3c0c400fd
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 2) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 403623397
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc4fff1003c4f0f13f3c4fc313ccc40f0c000c0030c3c0c4ff31
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce0300c30ce0f33833ce003f40cfd0f0f4333d0fcf403c2
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 2) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 2) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 467623397
noncomputable def c654tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc310c0c4f0310f0c40f0c000c0033000c300031
noncomputable def c654tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc40cf13f3c400f13ccc43f313fcc4f0f1
noncomputable def c654tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c654tll c654tlr
noncomputable def c654trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f43f3d003f43c3d000f4303d030f4333d
noncomputable def c654trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c33ce0ff380cce00f0800ce0c3383cce
noncomputable def c654tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c654trl c654trr
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c654t⟩
theorem c654tll_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tll.values = true := by
  decide +kernel
theorem c654tlr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tlr.values = true := by
  decide +kernel
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c654tll c654tlr (by decide +kernel) c654tll_closed c654tlr_closed
theorem c654trl_closed : every (GhostNGram.checkLocal c654M c654S 2) c654trl.values = true := by
  decide +kernel
theorem c654trr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654trr.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 2) c654tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c654trl c654trr (by decide +kernel) c654trl_closed c654trr_closed
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 2) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 531623397
noncomputable def c655tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c310c0c4f031030c40f0c000c0033000c300031
noncomputable def c655tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f13c3c40cf13f3c4ff310ccc4f3310fcc400f1
noncomputable def c655tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64561) c655tll c655tlr
noncomputable def c655trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x20fcf400fd033f43c3d000f4303d030f4333d
noncomputable def c655trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c33ce0ff380cce00f0800ce0c3383cce
noncomputable def c655tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c655trl c655trr
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c655t⟩
theorem c655tll_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tll.values = true := by
  decide +kernel
theorem c655tlr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tlr.values = true := by
  decide +kernel
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64561) c655tll c655tlr (by decide +kernel) c655tll_closed c655tlr_closed
theorem c655trl_closed : every (GhostNGram.checkLocal c655M c655S 2) c655trl.values = true := by
  decide +kernel
theorem c655trr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655trr.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 2) c655tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c655trl c655trr (by decide +kernel) c655trl_closed c655trr_closed
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 2) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 595623397
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc4fff1003c4f0f13f3c4fc313ccc40f0c000c0030c3c0c4ff31
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0c030f33833ce0ff380cfd00f083f3d0f0f4333d003f430ce
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 2) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 2) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 723623397
noncomputable def c657tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc400f13c3c4f3f100c300f0c000c033300fcc0f031
noncomputable def c657tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc330c33833ce0ff380cfd0ccf43f3d003f403c2
noncomputable def c657t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c657tl c657tr
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c657t⟩
theorem c657tl_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tl.values = true := by
  decide +kernel
theorem c657tr_closed : every (GhostNGram.checkLocal c657M c657S 2) c657tr.values = true := by
  decide +kernel
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 2) c657t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c657tl c657tr (by decide +kernel) c657tl_closed c657tr_closed
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 787623397
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3c4f3f1003c4f0f1033c4f0310ccc4030c000c0033003c303f31
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce030cc30ce0333833ce003f40cfd0c0f4333d0fcf403c2
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 2) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 2) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 851623397
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf03f43302003f4303dcc0f4c0fd303c4f031003c4c30c000c0030cf0c33c0f1
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc33ff0cc3c33cc3380c33cf0ccf3c2fcf0833c2fcc0803c2ccf0830ce
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62210) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 2) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 2) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62210) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 1107623397
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc4fff1003c4f0f13f3c4fc313ccc40f0c000c0030c3c0c4ff31
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fce030cc30ce0f33833ce003f40cfd0f0f4333d0fcf403c2
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 2) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 2) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 1171623397
noncomputable def c661tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0c4f0310f0c40f0c000c0033000c303031
noncomputable def c661tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cfc40cf13f3c400f13ccc43f313fcc4f0f1
noncomputable def c661tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c661tll c661tlr
noncomputable def c661trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33f43f3d003f43c3d000f4303d030f4333d
noncomputable def c661trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cc33ce0ff380cce00f0800ce0c3383cce
noncomputable def c661tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 194) c661trl c661trr
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c661t⟩
theorem c661tll_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tll.values = true := by
  decide +kernel
theorem c661tlr_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tlr.values = true := by
  decide +kernel
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c661tll c661tlr (by decide +kernel) c661tll_closed c661tlr_closed
theorem c661trl_closed : every (GhostNGram.checkLocal c661M c661S 2) c661trl.values = true := by
  decide +kernel
theorem c661trr_closed : every (GhostNGram.checkLocal c661M c661S 2) c661trr.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 2) c661tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 194) c661trl c661trr (by decide +kernel) c661trl_closed c661trr_closed
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 2) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 1235623397
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff10c0f4fcf1003c4f0f13cfc4fc313ccc40f0c000c0030c3c0c4ff31
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc0c330cf383fce003cc03c20c33800fd0ccf43f3d033f43cce
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 723623497
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3dfcf3c3103c433c00c3c30f0f0f3c
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f33bc3333cc3c203f4cfdf3f4cce
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 83623597
noncomputable def c664t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3003f403c20c33800f1000c0033c3c0c4303d
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 2 3 2 0xc0), c664t⟩
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 2) c664t.values = true := by
  decide +kernel
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 147623597
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cfc43ff13f3c40cf10f3c433f10c3c4f031003c4033c000c00f3003cf0f0f1
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff380cc30cf3830ce00f380fce033f43f3d003f4333d0c0f4033d03cf403c2
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 2) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 211623597
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3f13ffc4f0f13fcc400f13f3c4f0313f0c4033c000c00c3003cf0f331
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fce0330c3cce03c3830ce0cf380cfd00f083f3d0f0f4333d003f4030e
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 2) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 2) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 403623597
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc4f0f1033c4fcf103cf0f031000c0033000cf000f1
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c30ce0cf383fce003f40cfd0c0f4333d0fcf403c2
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 2) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 467623597
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff10cfc4f3f10f3c4f0f1033c4fcf1003c4f03100cc4033c000c00f3003cf030f1
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcc303f383fce00f3803c20c33833ce033f43f3d003f4333d0c0f4033d03cf40cc2
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 2) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 2) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 531623597
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc40cf13f3c4f3f13c0c400f1000c0033c03cf0f0f1
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x330c30ce0cf383fce033f403020ccf43f3d003f403c2
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 2) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 2) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 595623597
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff10c0f4fcf1003c4f0f13cfc4fc313ccc40f3c000c0033c3c0c4ff31
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3030330c00030cf383fce0300c03c20c33800fd0ccf43f3d033f43cce
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 2) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 2) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 787623597
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc4f0f13cfc4f031000c0033c03cf000f1
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33cc33ce0ff3803c20ccf43f3d003f430ce
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 2) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 2) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 851623597
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303d3cfc4fff13c3c4ff31003c4fcf13f0c40f3c3c0c40c3c000c0003c00cf0f331
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf30ff3800f30f3383f0e0c33833ce0f03803c20c03800fd0ccf43f3d033f4330e
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 2) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 2) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 1171623597
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff13c3c4fcf13cfc4f031000c0033c03cf000f1
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf30c33833ce0ff380cfd0ccf43f3d003f403c2
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12349) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 2) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 2) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12349) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 1235623597
noncomputable def c674tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0f4fcf13cfc4fff13c0c400f1000c0033c03cf0f0f1
noncomputable def c674tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3fce033cc03f300f0830ce0fcf400fd033f433ce
noncomputable def c674t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c674tl c674tr
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c674t⟩
theorem c674tl_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tl.values = true := by
  decide +kernel
theorem c674tr_closed : every (GhostNGram.checkLocal c674M c674S 2) c674tr.values = true := by
  decide +kernel
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 2) c674t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c674tl c674tr (by decide +kernel) c674tl_closed c674tr_closed
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 1693223217
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf7c3d3cf7ff10fc4ff130f40f1f0c7f310fc003003c30f0cfc3cf1
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0fff383ce3f38303333bffd0f083fd33f7cfd3ff7cce
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 1) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 1) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 2333223217
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcf7c3d3cf7ff10fc4ff130f40f1f0c7f310fc003003c30f0cfc3cf1
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0fff383ce3f38333333bffd0f083fd33f7cfd3ff7cce
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 2525223217
noncomputable def c677tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc43f000c00f0c3c33f0
noncomputable def c677tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f4f3dfcf4c3d0fc4ff1ffc7c3d
noncomputable def c677tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c677tll c677tlr
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3c30f3c3c0f3ff383330fcc3ce333bccefff7cfd0ff4ffd0f08fce
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c677t⟩
theorem c677tll_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tll.values = true := by
  decide +kernel
theorem c677tlr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tlr.values = true := by
  decide +kernel
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c677tll c677tlr (by decide +kernel) c677tll_closed c677tlr_closed
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 2589223217
noncomputable def c678t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c3c23338c3d00c3c3103c40fd
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c678t⟩
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  decide +kernel
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 4253223217
noncomputable def c679tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xc96e264065800048d33ac0001654003000359532d20000a05d658000281000000006000031592db8000d564b6e00000003281
noncomputable def c679tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xceb16ac5e532d25ab3324cb4d6accc933ac02b1794003325b5c5759602d6ac5d6596b5ab175975ad6ac4cb480accc9
noncomputable def c679tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2020111047345) c679tll c679tlr
noncomputable def c679trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xceb00b562e01965665898065d59962633ac00158b80004b71302019656493b4065d5924ed00000194c080658005626
noncomputable def c679trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x6756ac95b000cccb1cbc06700ac95b019c5ab256c0675599b3233ad5ad58b80670005b32019c5666cc800300ac72f
noncomputable def c679tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 887739864622) c679trl c679trr
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 887806936549) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x192dd5992b335ad4b5a80b5ab24564ab5616ac015800140018000), (unpackWindows 5 3 5 0x19d6019c032c0030000), c679t⟩
theorem c679tll_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tll.values = true := by
  decide +kernel
theorem c679tlr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tlr.values = true := by
  decide +kernel
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2020111047345) c679tll c679tlr (by decide +kernel) c679tll_closed c679tlr_closed
theorem c679trl_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trl.values = true := by
  decide +kernel
theorem c679trr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679trr.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 2) c679tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 887739864622) c679trl c679trr (by decide +kernel) c679trl_closed c679trr_closed
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 2) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 887806936549) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 4893223217
noncomputable def c680tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1b0c15d5ec034305757b0170c15d5ec06f9a5757b00de695d5ec05f9a5757b031e695d5ec0c7965757b017e595d5ec06f965757b0006595d5ec00000000060000315d5ec037965757b0006695d5ec0
noncomputable def c680tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xcdf3abd6ad32fceaf5ab7cbf3abd6ad000ceaf5ab400300035950000eaf666406f3abd6ad34300001654065800048d86160001656185800028132d20000a070b580002810000000ca0710c0000595
noncomputable def c680tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3370498481856) c680tlll c680tllr
noncomputable def c680tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xcdf3abd5cd32fceaf5737cbf3abd5cd000ceaf573569d8005bb96a760016ee406f3abd5cdf37ceaf5ad7cbf3abd6b5337ceaf5ad406f3abd6b5863ceaf5ab40033abd6b532fceaf5ad618f3abd6b5
noncomputable def c680tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8620eaf678406595d54f53360eaf6784cb83abd9e1f2e0eaf6787cd83abd9e16c300015777cd480aedd55c300015777cb480aedd5863ceaf5734cb480aedd5335202bb7540683abd9e1
noncomputable def c680tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4183091303885) c680tlrl c680tlrr
noncomputable def c680tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4183091304109) c680tll c680tlr
noncomputable def c680trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1b0c000572e34300015cb970c000572e01960015c98000006530200015eccc0a185800572e6f9a57553d4de695d54f55f9a57553d71e595d54f55f9657553d5be595d54f5019a57553d71e695d54f5
noncomputable def c680trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x17e6d7b3f42019b5ecfd08de6d7b3f426f975ecfd08de5d7b3f425f975ecfd0b1e5d7b3f42000d5ecfd08cd800b7c3af36002df0e8cb800b7c3a01a000170ea1880005c3af2e002df0e8065d7b3f42
noncomputable def c680trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3370475607854) c680trll c680trlr
noncomputable def c680trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x6696ee8276f965bba09f1e596ee82737965bba09fcd480b776e01965bba09d7e596ee827f2d202dddbb10c57b3f4232d202dddb970c57b3f42c79b5ecfd08d0c57b3f426c315ecfd08cd480b776e
noncomputable def c680trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xf36002bab8e18800aeae3f2e002bab8c06800aeae332e002bab8ccd800aeae36c3002ba0bcd0c00ae82f5c3002ba0bf1e696ee8275f9a5bba09dbe696ee827000c02ba0bf10c00ae82f
noncomputable def c680trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 955251615783) c680trrl c680trrr
noncomputable def c680tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1917392207682) c680trl c680trr
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954982028533) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xeaf405b95d5015c00140018000), (unpackWindows 33 3 5 0x431ef37c66fbcbf197e01bd8861b0c2e1834310c43cd819b0f2e065c006863cd6f9abf34de680cdc796df2d7e59bcb8616032fcd499a9f2d265a40030000), c680t⟩
theorem c680tlll_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tlll.values = true := by
  decide +kernel
theorem c680tllr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tllr.values = true := by
  decide +kernel
theorem c680tll_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3370498481856) c680tlll c680tllr (by decide +kernel) c680tlll_closed c680tllr_closed
theorem c680tlrl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tlrl.values = true := by
  decide +kernel
theorem c680tlrr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tlrr.values = true := by
  decide +kernel
theorem c680tlr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4183091303885) c680tlrl c680tlrr (by decide +kernel) c680tlrl_closed c680tlrr_closed
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4183091304109) c680tll c680tlr (by decide +kernel) c680tll_closed c680tlr_closed
theorem c680trll_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trll.values = true := by
  decide +kernel
theorem c680trlr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trlr.values = true := by
  decide +kernel
theorem c680trl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3370475607854) c680trll c680trlr (by decide +kernel) c680trll_closed c680trlr_closed
theorem c680trrl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trrl.values = true := by
  decide +kernel
theorem c680trrr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trrr.values = true := by
  decide +kernel
theorem c680trr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 955251615783) c680trrl c680trrr (by decide +kernel) c680trrl_closed c680trrr_closed
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1917392207682) c680trl c680trr (by decide +kernel) c680trl_closed c680trr_closed
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954982028533) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 5533223217
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfdfcf40fdf0f7ff130f4f3d03c7c31fcc4f3000c0330fcc3cf1
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0f0c3cf0f0f0c0c3c30f3c33f38ccef33bffd0ff4ffd0f0bfce
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 6173223217
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfd30f7c3d03f7c3103c4ff000c03f0ffc03f1
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0f0fcf3f30c3fcce03cc3c23ff7ffd333b0f3
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 7709223217
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc4303d3c3c4fcf13cfc4f3313fcc4f031000c00c303f0c400f1
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30f03c3c3cce0cf383fce033f403c20ccf43f3d003f430ce
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15421) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 2) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 2) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15421) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 9373223217
noncomputable def c684tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c7f3103c7c3100c003130c4f31
noncomputable def c684tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf433d3cf4c3d3fc7ff100f7c3d
noncomputable def c684tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c684tll c684tlr
noncomputable def c684trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3380c20f08ffd33f7cfd0ff7ffd
noncomputable def c684trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3ffcef3383ce3f38303
noncomputable def c684tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c684trl c684trr
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c684t⟩
theorem c684tll_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tll.values = true := by
  decide +kernel
theorem c684tlr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tlr.values = true := by
  decide +kernel
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c684tll c684tlr (by decide +kernel) c684tll_closed c684tlr_closed
theorem c684trl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684trl.values = true := by
  decide +kernel
theorem c684trr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684trr.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c684trl c684trr (by decide +kernel) c684trl_closed c684trr_closed
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 10013223217
noncomputable def c685tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf13cc7f3103c4c3100c00f000c7c31
noncomputable def c685tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf7c3d0cf403d0fc4ff1ffc4c3d
noncomputable def c685tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c685tll c685tlr
noncomputable def c685trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcefff40c20f083fd03f4cfdf3f4ffd
noncomputable def c685trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3ffcef3383ce3f38333
noncomputable def c685tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c685trl c685trr
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c685t⟩
theorem c685tll_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tll.values = true := by
  decide +kernel
theorem c685tlr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tlr.values = true := by
  decide +kernel
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c685tll c685tlr (by decide +kernel) c685tll_closed c685tlr_closed
theorem c685trl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685trl.values = true := by
  decide +kernel
theorem c685trr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685trr.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c685trl c685trr (by decide +kernel) c685trl_closed c685trr_closed
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 10653223217
noncomputable def c686tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf13fc7f3103c4cf1f0c433100c003130c4f31
noncomputable def c686tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff40fd33f7cfd0cf4f3d00f4c3df0f7f3d
noncomputable def c686tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c686tll c686tlr
noncomputable def c686trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33bc0e0338cce0f0800efff40020308c0e
noncomputable def c686trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0c0c00f3f3bfce000cc0f
noncomputable def c686tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c686trl c686trr
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c686t⟩
theorem c686tll_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tll.values = true := by
  decide +kernel
theorem c686tlr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tlr.values = true := by
  decide +kernel
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c686tll c686tlr (by decide +kernel) c686tll_closed c686tlr_closed
theorem c686trl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686trl.values = true := by
  decide +kernel
theorem c686trr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686trr.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c686trl c686trr (by decide +kernel) c686trl_closed c686trr_closed
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 11293223217
noncomputable def c687tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4f31fcc40f130c7c3100c00f000c4331
noncomputable def c687tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4f3dfcf40fd30f7c3d3fc7ff100f433d
noncomputable def c687tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c687tll c687tlr
noncomputable def c687trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccef338c0ef0380ce03083c23ff7ffd000800e
noncomputable def c687trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0f0ccc00f3f3bfce00ccc0f
noncomputable def c687tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c687trl c687trr
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c687t⟩
theorem c687tll_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tll.values = true := by
  decide +kernel
theorem c687tlr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tlr.values = true := by
  decide +kernel
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c687tll c687tlr (by decide +kernel) c687tll_closed c687tlr_closed
theorem c687trl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687trl.values = true := by
  decide +kernel
theorem c687trr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687trr.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c687trl c687trr (by decide +kernel) c687trl_closed c687trr_closed
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 11933223217
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd03f4f3dfcf4cfd30f7cf1ffc7f3100c3c3103c7c3d
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0f003cc0f0c3cfceff38ccefff43c2f338003
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 12573223217
noncomputable def c689tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfd03f4cfd3cf4c3df0f7f3d0fc40f1f3c7c3100c00f0fcc7ff1
noncomputable def c689tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0ff03c00f303c30fff3bcce3f383c23ff7ffd3338033
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c689t⟩
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  decide +kernel
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 14109223217
noncomputable def c690tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30f7c3d03f7c3100c0cf0f3c00f1
noncomputable def c690tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3ff33833f3cfc3c20ff4ffdfff4cce
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c690t⟩
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  decide +kernel
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 15773223217
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f4cfd3cf4c3df0f7f3d3fc4cf1f3c7f3100c3c3103c7ff1
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc3033f3bfce0cfcccef33bffd0ff4ffd0f083ce
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 16413223217
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfd3cf7f3d30f4ff1ffc7c3df3c40f133c7c3100c00f0fcc43f1
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3f0cccfceff3833ff3383c23338ffdf3f43fdfff43ce
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 20509223237
noncomputable def c693tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcf6165583c63d859560f18c6165583c019859560f0cc6165583c7b1859560f18c796558247b1e59560900679655824000000006000001655b98331e5956090003165583c
noncomputable def c693tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6800b2e54332002cb950d0e00bbcc864380017321f0e0005cc8643802ef320cf66e5583c63d9b9560f18c66e5583c0199b9560f0cc66e5583c7b19b9560f0d0e0005cc8
noncomputable def c693tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 920999996) c693tlll c693tllr
noncomputable def c693tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4ab7281019e00012352f7800028133d20000a05e9780002810000000ca04cc81772e5463205dcb9518f800b2e547b2002cb950cf800b2e5401a05dcb951ec81772e54
noncomputable def c693tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x18c617797ad7b185de5eb406617797ad33d802e5eb58f600b97ad33185de5eb4cc600b97ad631802e5eb40034ab77957a5e0001e540030003795019802e5eb5ec600b97ad
noncomputable def c693tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1714899912597) c693tlrl c693tlrr
noncomputable def c693tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702955265620) c693tll c693tlr
noncomputable def c693trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ec800b95f133e002e57c4cc800b95f163d20015fb406800b95f1632002e57c5ec780054e5331e02ed394cc780054e533d202cbf5406796554dd631e00153958c780bb4e5
noncomputable def c693trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x66172b64233185cad909e97800593e33d200164f98f4800593e000c5cad908000006530200015b94c098c817795f101a05de57c4cc817795f17b205de57c40678005926
noncomputable def c693trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1715840194033) c693trll c693trlr
noncomputable def c693trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1ec66f2b64233d9bcad908cc66f2b642000dbcad9080666f2b6426319bcad908cc7972b642631e5cad9098f6172b6427b185cad908cf6172b642019e5cad909ec7972b642
noncomputable def c693trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xcf480b2abf63d202caafdec79772aa7331e5dcaa9d8c79772aa7000c02caafd8c780b2aa77b1e02caa9c06780b2aa733d202ee5f98f480bb97e331e02caa9c0679772aa7
noncomputable def c693trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1715419133506) c693trrl c693trrr
noncomputable def c693tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702441956930) c693trl c693trr
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2104399781321) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x5d977901732adcb2a9772016400140018000), (unpackWindows 21 3 5 0x31f033e0f6418c8199001a0f63d8c7998f7a5e033d8f619ec7b18c630cc600cc63d267a40030000), c693t⟩
theorem c693tlll_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tlll.values = true := by
  decide +kernel
theorem c693tllr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tllr.values = true := by
  decide +kernel
theorem c693tll_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 920999996) c693tlll c693tllr (by decide +kernel) c693tlll_closed c693tllr_closed
theorem c693tlrl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tlrl.values = true := by
  decide +kernel
theorem c693tlrr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tlrr.values = true := by
  decide +kernel
theorem c693tlr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1714899912597) c693tlrl c693tlrr (by decide +kernel) c693tlrl_closed c693tlrr_closed
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702955265620) c693tll c693tlr (by decide +kernel) c693tll_closed c693tlr_closed
theorem c693trll_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trll.values = true := by
  decide +kernel
theorem c693trlr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trlr.values = true := by
  decide +kernel
theorem c693trl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1715840194033) c693trll c693trlr (by decide +kernel) c693trll_closed c693trlr_closed
theorem c693trrl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trrl.values = true := by
  decide +kernel
theorem c693trrr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trrr.values = true := by
  decide +kernel
theorem c693trr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1715419133506) c693trrl c693trrr (by decide +kernel) c693trrl_closed c693trrr_closed
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702441956930) c693trl c693trr (by decide +kernel) c693trl_closed c693trr_closed
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 2) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2104399781321) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 20509223297
noncomputable def c694tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4cccf333cf000c00f033c00cc
noncomputable def c694tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcf7c3d3cf7ff103c7cf10fc4c3d
noncomputable def c694tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c694tll c694tlr
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cff03fff3803f0cffcce0f08cce3ff4cfdf3f43fdfff4fce
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c694t⟩
theorem c694tll_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tll.values = true := by
  decide +kernel
theorem c694tlr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tlr.values = true := by
  decide +kernel
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c694tll c694tlr (by decide +kernel) c694tll_closed c694tlr_closed
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 20509223337
noncomputable def c695tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0cf03030c3c3000c00c033003c0c0c
noncomputable def c695tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc7cf10fc7f313333cccf0c40f1
noncomputable def c695tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 204) c695tll c695tlr
noncomputable def c695trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff7cfd0ff40fdf0f4f3dfcf4cfd
noncomputable def c695trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcfce0f08ccef33bfce
noncomputable def c695tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c695trl c695trr
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c695t⟩
theorem c695tll_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tll.values = true := by
  decide +kernel
theorem c695tlr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tlr.values = true := by
  decide +kernel
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 204) c695tll c695tlr (by decide +kernel) c695tll_closed c695tlr_closed
theorem c695trl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695trl.values = true := by
  decide +kernel
theorem c695trr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695trr.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c695trl c695trr (by decide +kernel) c695trl_closed c695trr_closed
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part186
