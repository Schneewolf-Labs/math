import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c2042M : Machine 4 := unpackMachine4 2590628677
noncomputable def c2042t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f03cc8330e03f34f0cd00f34f03200cc43ff00c0f030f0000c3f0300cfc000f1
noncomputable def c2042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c2042t⟩
theorem c2042t_closed : every (GhostNGram.checkLocal c2042M c2042S 2) c2042t.values = true := by
  decide +kernel
noncomputable def c2042 : VerifiedNonhalting4 := ⟨c2042M,
  GhostNGram.check_neverHalts c2042M c2042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2042t_closed)⟩
noncomputable def c2043M : Machine 4 := unpackMachine4 3870628677
noncomputable def c2043t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0f03cc8330e3c0c803cd03f340332003c43ff00c0f030f0000c3f0300cfc0f0cd
noncomputable def c2043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3300), (unpackWindows 3 3 2 0xf0c0), c2043t⟩
theorem c2043t_closed : every (GhostNGram.checkLocal c2043M c2043S 2) c2043t.values = true := by
  decide +kernel
noncomputable def c2043 : VerifiedNonhalting4 := ⟨c2043M,
  GhostNGram.check_neverHalts c2043M c2043S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2043t_closed)⟩
noncomputable def c2044M : Machine 4 := unpackMachine4 7710628677
noncomputable def c2044tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c0f0f3fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c2044tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e0303cf3323fcc8330e3ff34f0323c334fccd3cf34fc32
noncomputable def c2044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2044tl c2044tr
noncomputable def c2044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2044t⟩
theorem c2044tl_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tl.values = true := by
  decide +kernel
theorem c2044tr_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044tr.values = true := by
  decide +kernel
theorem c2044t_closed : every (GhostNGram.checkLocal c2044M c2044S 2) c2044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2044tl c2044tr (by decide +kernel) c2044tl_closed c2044tr_closed
noncomputable def c2044 : VerifiedNonhalting4 := ⟨c2044M,
  GhostNGram.check_neverHalts c2044M c2044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2044t_closed)⟩
noncomputable def c2045M : Machine 4 := unpackMachine4 8990628677
noncomputable def c2045tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3f330ffcc03c30000c03030fc0c3fc30
noncomputable def c2045tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f3fff00c0f3f3f00f3c3fcf00cfc03ff0
noncomputable def c2045tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c2045tll c2045tlr
noncomputable def c2045trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff34f3cd03f34fccd003c400cd3c33403cd
noncomputable def c2045trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c330e0fc380f323f0c803323ccc8ff32
noncomputable def c2045tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2045trl c2045trr
noncomputable def c2045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c2045tl c2045tr
noncomputable def c2045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2045t⟩
theorem c2045tll_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tll.values = true := by
  decide +kernel
theorem c2045tlr_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tlr.values = true := by
  decide +kernel
theorem c2045tl_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c2045tll c2045tlr (by decide +kernel) c2045tll_closed c2045tlr_closed
theorem c2045trl_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045trl.values = true := by
  decide +kernel
theorem c2045trr_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045trr.values = true := by
  decide +kernel
theorem c2045tr_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2045trl c2045trr (by decide +kernel) c2045trl_closed c2045trr_closed
theorem c2045t_closed : every (GhostNGram.checkLocal c2045M c2045S 2) c2045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c2045tl c2045tr (by decide +kernel) c2045tl_closed c2045tr_closed
noncomputable def c2045 : VerifiedNonhalting4 := ⟨c2045M,
  GhostNGram.check_neverHalts c2045M c2045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2045t_closed)⟩
noncomputable def c2046M : Machine 4 := unpackMachine4 10270628677
noncomputable def c2046tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c3f330ffcc03c30000c03030fc0c3fc30
noncomputable def c2046tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0f3fff00c0f3f3f00f3c3fcf00cfc03ff0
noncomputable def c2046tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258288) c2046tll c2046tlr
noncomputable def c2046trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc80fcd3ff3403cd00334f0cd3f334f3cd
noncomputable def c2046trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c330e0fc380f323f0c803323ccc8ff32
noncomputable def c2046tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2046trl c2046trr
noncomputable def c2046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2046tl c2046tr
noncomputable def c2046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2046t⟩
theorem c2046tll_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tll.values = true := by
  decide +kernel
theorem c2046tlr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tlr.values = true := by
  decide +kernel
theorem c2046tl_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258288) c2046tll c2046tlr (by decide +kernel) c2046tll_closed c2046tlr_closed
theorem c2046trl_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046trl.values = true := by
  decide +kernel
theorem c2046trr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046trr.values = true := by
  decide +kernel
theorem c2046tr_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2046trl c2046trr (by decide +kernel) c2046trl_closed c2046trr_closed
theorem c2046t_closed : every (GhostNGram.checkLocal c2046M c2046S 2) c2046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2046tl c2046tr (by decide +kernel) c2046tl_closed c2046tr_closed
noncomputable def c2046 : VerifiedNonhalting4 := ⟨c2046M,
  GhostNGram.check_neverHalts c2046M c2046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2046t_closed)⟩
noncomputable def c2047M : Machine 4 := unpackMachine4 14110628677
noncomputable def c2047tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10cfc03ff00c0f030f0000c3f0300ccc03cf0
noncomputable def c2047tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fc0f320cc38f0320333403cd03f340332
noncomputable def c2047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2047tl c2047tr
noncomputable def c2047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2047t⟩
theorem c2047tl_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tl.values = true := by
  decide +kernel
theorem c2047tr_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047tr.values = true := by
  decide +kernel
theorem c2047t_closed : every (GhostNGram.checkLocal c2047M c2047S 2) c2047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2047tl c2047tr (by decide +kernel) c2047tl_closed c2047tr_closed
noncomputable def c2047 : VerifiedNonhalting4 := ⟨c2047M,
  GhostNGram.check_neverHalts c2047M c2047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2047t_closed)⟩
noncomputable def c2048M : Machine 4 := unpackMachine4 20510628677
noncomputable def c2048tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3f0003c3f0f0ff3c3f330000c3f030ff0c3ff30
noncomputable def c2048tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33400f100fc430fc0c0f03c3c003f03cfc
noncomputable def c2048tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c2048tll c2048tlr
noncomputable def c2048trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0e3fcc8300e3c038fc323cf34ffcd3c0c8f332
noncomputable def c2048trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fc303f030fcff0e0cc38f30e0fc38003f
noncomputable def c2048tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c2048trl c2048trr
noncomputable def c2048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64717) c2048tl c2048tr
noncomputable def c2048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2048t⟩
theorem c2048tll_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048tll.values = true := by
  decide +kernel
theorem c2048tlr_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048tlr.values = true := by
  decide +kernel
theorem c2048tl_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c2048tll c2048tlr (by decide +kernel) c2048tll_closed c2048tlr_closed
theorem c2048trl_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048trl.values = true := by
  decide +kernel
theorem c2048trr_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048trr.values = true := by
  decide +kernel
theorem c2048tr_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c2048trl c2048trr (by decide +kernel) c2048trl_closed c2048trr_closed
theorem c2048t_closed : every (GhostNGram.checkLocal c2048M c2048S 2) c2048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64717) c2048tl c2048tr (by decide +kernel) c2048tl_closed c2048tr_closed
noncomputable def c2048 : VerifiedNonhalting4 := ⟨c2048M,
  GhostNGram.check_neverHalts c2048M c2048S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2048t_closed)⟩
noncomputable def c2049M : Machine 4 := unpackMachine4 21790628677
noncomputable def c2049tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c0f0f3fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c2049tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e030fcf3323fcc8330e3ff34f0323c334fccd3cf34fc32
noncomputable def c2049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2049tl c2049tr
noncomputable def c2049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2049t⟩
theorem c2049tl_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049tl.values = true := by
  decide +kernel
theorem c2049tr_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049tr.values = true := by
  decide +kernel
theorem c2049t_closed : every (GhostNGram.checkLocal c2049M c2049S 2) c2049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2049tl c2049tr (by decide +kernel) c2049tl_closed c2049tr_closed
noncomputable def c2049 : VerifiedNonhalting4 := ⟨c2049M,
  GhostNGram.check_neverHalts c2049M c2049S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2049t_closed)⟩
noncomputable def c2050M : Machine 4 := unpackMachine4 23070628677
noncomputable def c2050tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f000f1fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c2050tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0e030fcff32003c8330e3c0c8fc323f334f3cd3ff34f332
noncomputable def c2050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2050tl c2050tr
noncomputable def c2050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2050t⟩
theorem c2050tl_closed : every (GhostNGram.checkLocal c2050M c2050S 2) c2050tl.values = true := by
  decide +kernel
theorem c2050tr_closed : every (GhostNGram.checkLocal c2050M c2050S 2) c2050tr.values = true := by
  decide +kernel
theorem c2050t_closed : every (GhostNGram.checkLocal c2050M c2050S 2) c2050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2050tl c2050tr (by decide +kernel) c2050tl_closed c2050tr_closed
noncomputable def c2050 : VerifiedNonhalting4 := ⟨c2050M,
  GhostNGram.check_neverHalts c2050M c2050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2050t_closed)⟩
noncomputable def c2051M : Machine 4 := unpackMachine4 110628677
noncomputable def c2051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf30ff3e330f33ef0c833e3cfbccdc3c4ccd30f0030f0c303c03c4c32
noncomputable def c2051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2051t⟩
theorem c2051t_closed : every (GhostNGram.checkLocal c2051M c2051S 1) c2051t.values = true := by
  decide +kernel
noncomputable def c2051 : VerifiedNonhalting4 := ⟨c2051M,
  GhostNGram.check_neverHalts c2051M c2051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2051t_closed)⟩
noncomputable def c2052M : Machine 4 := unpackMachine4 174628677
noncomputable def c2052t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x330fcc33cfbc320cfbf3ef33700d3334c3c00c3c3003c4c32
noncomputable def c2052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2052t⟩
theorem c2052t_closed : every (GhostNGram.checkLocal c2052M c2052S 1) c2052t.values = true := by
  decide +kernel
noncomputable def c2052 : VerifiedNonhalting4 := ⟨c2052M,
  GhostNGram.check_neverHalts c2052M c2052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2052t_closed)⟩
noncomputable def c2053M : Machine 4 := unpackMachine4 430628677
noncomputable def c2053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd3cf3f3c03c7c3c00c3c3030f033c
noncomputable def c2053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30ff3e330c33ef0c8cf2f3c8f3e
noncomputable def c2053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2053tl c2053tr
noncomputable def c2053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2053t⟩
theorem c2053tl_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tl.values = true := by
  decide +kernel
theorem c2053tr_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053tr.values = true := by
  decide +kernel
theorem c2053t_closed : every (GhostNGram.checkLocal c2053M c2053S 1) c2053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2053tl c2053tr (by decide +kernel) c2053tl_closed c2053tr_closed
noncomputable def c2053 : VerifiedNonhalting4 := ⟨c2053M,
  GhostNGram.check_neverHalts c2053M c2053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2053t_closed)⟩
noncomputable def c2054M : Machine 4 := unpackMachine4 750628677
noncomputable def c2054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf3f3ccf3ef0c833efcf80f13334c3c00c3c30f0f3ccd
noncomputable def c2054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2054t⟩
theorem c2054t_closed : every (GhostNGram.checkLocal c2054M c2054S 1) c2054t.values = true := by
  decide +kernel
noncomputable def c2054 : VerifiedNonhalting4 := ⟨c2054M,
  GhostNGram.check_neverHalts c2054M c2054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2054t_closed)⟩
noncomputable def c2055M : Machine 4 := unpackMachine4 814628677
noncomputable def c2055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337c0d3337c3100c3c3030f00f1
noncomputable def c2055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cfc3333ccf3e30fbc3e0cfbf3e
noncomputable def c2055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2055tl c2055tr
noncomputable def c2055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2055t⟩
theorem c2055tl_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tl.values = true := by
  decide +kernel
theorem c2055tr_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055tr.values = true := by
  decide +kernel
theorem c2055t_closed : every (GhostNGram.checkLocal c2055M c2055S 1) c2055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2055tl c2055tr (by decide +kernel) c2055tl_closed c2055tr_closed
noncomputable def c2055 : VerifiedNonhalting4 := ⟨c2055M,
  GhostNGram.check_neverHalts c2055M c2055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2055t_closed)⟩
noncomputable def c2056M : Machine 4 := unpackMachine4 878628677
noncomputable def c2056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fcf833e3cfbc33f0c8ccdf334c3c00c3c3003c7c3e
noncomputable def c2056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2056t⟩
theorem c2056t_closed : every (GhostNGram.checkLocal c2056M c2056S 1) c2056t.values = true := by
  decide +kernel
noncomputable def c2056 : VerifiedNonhalting4 := ⟨c2056M,
  GhostNGram.check_neverHalts c2056M c2056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2056t_closed)⟩
noncomputable def c2057M : Machine 4 := unpackMachine4 1342628677
noncomputable def c2057tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0cbf0323c33400f1c03c7f0cd30cf0033cc0cf0303c000c3f0303c0f3c33c
noncomputable def c2057tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccfff33c3ccf3333fcccfcf33ff33e0333f333ecc3c8333e3ccfb0ccf
noncomputable def c2057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2057tl c2057tr
noncomputable def c2057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2057t⟩
theorem c2057tl_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tl.values = true := by
  decide +kernel
theorem c2057tr_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057tr.values = true := by
  decide +kernel
theorem c2057t_closed : every (GhostNGram.checkLocal c2057M c2057S 2) c2057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2057tl c2057tr (by decide +kernel) c2057tl_closed c2057tr_closed
noncomputable def c2057 : VerifiedNonhalting4 := ⟨c2057M,
  GhostNGram.check_neverHalts c2057M c2057S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2057t_closed)⟩
noncomputable def c2058M : Machine 4 := unpackMachine4 2622628677
noncomputable def c2058tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc343ff00c0f000f10c3c03cf0000c3f0300ccc033f0
noncomputable def c2058tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccf00cc80f320ccf8f0320333403cd03f340c32
noncomputable def c2058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2058tl c2058tr
noncomputable def c2058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2058t⟩
theorem c2058tl_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tl.values = true := by
  decide +kernel
theorem c2058tr_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058tr.values = true := by
  decide +kernel
theorem c2058t_closed : every (GhostNGram.checkLocal c2058M c2058S 2) c2058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2058tl c2058tr (by decide +kernel) c2058tl_closed c2058tr_closed
noncomputable def c2058 : VerifiedNonhalting4 := ⟨c2058M,
  GhostNGram.check_neverHalts c2058M c2058S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2058t_closed)⟩
noncomputable def c2059M : Machine 4 := unpackMachine4 7742628677
noncomputable def c2059tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c337f0cd003c4f33cfccf00cf100cf0f03cfc0f00330000c3f0300c0f0333c
noncomputable def c2059tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f33ffccf0333cf33efccf83ccfff3c83cf23f3c8f0f2fc0c830f2fc3c8333e
noncomputable def c2059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2059tl c2059tr
noncomputable def c2059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2059t⟩
theorem c2059tl_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tl.values = true := by
  decide +kernel
theorem c2059tr_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059tr.values = true := by
  decide +kernel
theorem c2059t_closed : every (GhostNGram.checkLocal c2059M c2059S 2) c2059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2059tl c2059tr (by decide +kernel) c2059tl_closed c2059tr_closed
noncomputable def c2059 : VerifiedNonhalting4 := ⟨c2059M,
  GhostNGram.check_neverHalts c2059M c2059S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2059t_closed)⟩
noncomputable def c2060M : Machine 4 := unpackMachine4 9022628677
noncomputable def c2060t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c0f320ccf80fcd3c33403cd3c0c803310ffc0303c0f3c00030fc0c030f00cfc000f1
noncomputable def c2060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2060t⟩
theorem c2060t_closed : every (GhostNGram.checkLocal c2060M c2060S 2) c2060t.values = true := by
  decide +kernel
noncomputable def c2060 : VerifiedNonhalting4 := ⟨c2060M,
  GhostNGram.check_neverHalts c2060M c2060S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2060t_closed)⟩
noncomputable def c2061M : Machine 4 := unpackMachine4 10302628677
noncomputable def c2061t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x333c0f320ccf8f03200f340fcd00cc800f10ffc0303c0f3c00030fc0c030f00cfc0f0cd
noncomputable def c2061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2061t⟩
theorem c2061t_closed : every (GhostNGram.checkLocal c2061M c2061S 2) c2061t.values = true := by
  decide +kernel
noncomputable def c2061 : VerifiedNonhalting4 := ⟨c2061M,
  GhostNGram.check_neverHalts c2061M c2061S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2061t_closed)⟩
noncomputable def c2062M : Machine 4 := unpackMachine4 14142628677
noncomputable def c2062tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc337f33c003c4f0cdfc0f0333c000c3f0300c0f0f33c
noncomputable def c2062tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fc0cff0f3fcfcff0ccf8f33efc0c8f0f2fc3cbf33e
noncomputable def c2062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2062tl c2062tr
noncomputable def c2062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2062t⟩
theorem c2062tl_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tl.values = true := by
  decide +kernel
theorem c2062tr_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062tr.values = true := by
  decide +kernel
theorem c2062t_closed : every (GhostNGram.checkLocal c2062M c2062S 2) c2062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2062tl c2062tr (by decide +kernel) c2062tl_closed c2062tr_closed
noncomputable def c2062 : VerifiedNonhalting4 := ⟨c2062M,
  GhostNGram.check_neverHalts c2062M c2062S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2062t_closed)⟩
noncomputable def c2063M : Machine 4 := unpackMachine4 16702628677
noncomputable def c2063t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33fcf0320ccf800f1000c3f0300c0f0f0cd
noncomputable def c2063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0xf0c0), c2063t⟩
theorem c2063t_closed : every (GhostNGram.checkLocal c2063M c2063S 2) c2063t.values = true := by
  decide +kernel
noncomputable def c2063 : VerifiedNonhalting4 := ⟨c2063M,
  GhostNGram.check_neverHalts c2063M c2063S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2063t_closed)⟩
noncomputable def c2064M : Machine 4 := unpackMachine4 20542628677
noncomputable def c2064tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff13c3340ffc0fff000f103fc0303c000c3f03000fc033fc
noncomputable def c2064tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffcfffe033fc33ff0cff8f3fe0ccf8f0fe3f3f83ffe
noncomputable def c2064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2064tl c2064tr
noncomputable def c2064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2064t⟩
theorem c2064tl_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064tl.values = true := by
  decide +kernel
theorem c2064tr_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064tr.values = true := by
  decide +kernel
theorem c2064t_closed : every (GhostNGram.checkLocal c2064M c2064S 2) c2064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2064tl c2064tr (by decide +kernel) c2064tl_closed c2064tr_closed
noncomputable def c2064 : VerifiedNonhalting4 := ⟨c2064M,
  GhostNGram.check_neverHalts c2064M c2064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2064t_closed)⟩
noncomputable def c2065M : Machine 4 := unpackMachine4 21822628677
noncomputable def c2065tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3343cfc003c403f10ffc0303c000c3f0300cfc030fc
noncomputable def c2065tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cff3ccf830ff033fcf03e03f34f03203cc8333e
noncomputable def c2065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2065tl c2065tr
noncomputable def c2065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c2065t⟩
theorem c2065tl_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tl.values = true := by
  decide +kernel
theorem c2065tr_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065tr.values = true := by
  decide +kernel
theorem c2065t_closed : every (GhostNGram.checkLocal c2065M c2065S 2) c2065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2065tl c2065tr (by decide +kernel) c2065tl_closed c2065tr_closed
noncomputable def c2065 : VerifiedNonhalting4 := ⟨c2065M,
  GhostNGram.check_neverHalts c2065M c2065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2065t_closed)⟩
noncomputable def c2066M : Machine 4 := unpackMachine4 1285036677
noncomputable def c2066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133c7c3c33f3cfc03c30f000c3030f0c0c3c
noncomputable def c2066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0e0c3cf0f3337ccd0fc4ff1ffc7c32
noncomputable def c2066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2066tl c2066tr
noncomputable def c2066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2066t⟩
theorem c2066tl_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tl.values = true := by
  decide +kernel
theorem c2066tr_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066tr.values = true := by
  decide +kernel
theorem c2066t_closed : every (GhostNGram.checkLocal c2066M c2066S 1) c2066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2066tl c2066tr (by decide +kernel) c2066tl_closed c2066tr_closed
noncomputable def c2066 : VerifiedNonhalting4 := ⟨c2066M,
  GhostNGram.check_neverHalts c2066M c2066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2066t_closed)⟩
noncomputable def c2067M : Machine 4 := unpackMachine4 1301036677
noncomputable def c2067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1f0f0cfcf3f30f000c3c3003c0c3c
noncomputable def c2067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff03830f3c3fccd3fc7ff13337c32
noncomputable def c2067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2067tl c2067tr
noncomputable def c2067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2067t⟩
theorem c2067tl_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tl.values = true := by
  decide +kernel
theorem c2067tr_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067tr.values = true := by
  decide +kernel
theorem c2067t_closed : every (GhostNGram.checkLocal c2067M c2067S 1) c2067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2067tl c2067tr (by decide +kernel) c2067tl_closed c2067tr_closed
noncomputable def c2067 : VerifiedNonhalting4 := ⟨c2067M,
  GhostNGram.check_neverHalts c2067M c2067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2067t_closed)⟩
noncomputable def c2068M : Machine 4 := unpackMachine4 1304236677
noncomputable def c2068tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf10fc40f133f3cfc33c70f030f3c3000c303003c3c3c
noncomputable def c2068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0f003cc0f0c3fccdf0cbc0dffc4c0d3337c0e
noncomputable def c2068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2068tl c2068tr
noncomputable def c2068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2068t⟩
theorem c2068tl_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tl.values = true := by
  decide +kernel
theorem c2068tr_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068tr.values = true := by
  decide +kernel
theorem c2068t_closed : every (GhostNGram.checkLocal c2068M c2068S 1) c2068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2068tl c2068tr (by decide +kernel) c2068tl_closed c2068tr_closed
noncomputable def c2068 : VerifiedNonhalting4 := ⟨c2068M,
  GhostNGram.check_neverHalts c2068M c2068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2068t_closed)⟩
noncomputable def c2069M : Machine 4 := unpackMachine4 1310636677
noncomputable def c2069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf133f3cfc03c70f030f3c3000c303003c3c3c
noncomputable def c2069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3cc0ff03c30ff337c323fc7ff13337c0e
noncomputable def c2069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2069tl c2069tr
noncomputable def c2069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2069t⟩
theorem c2069tl_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tl.values = true := by
  decide +kernel
theorem c2069tr_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069tr.values = true := by
  decide +kernel
theorem c2069t_closed : every (GhostNGram.checkLocal c2069M c2069S 1) c2069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2069tl c2069tr (by decide +kernel) c2069tl_closed c2069tr_closed
noncomputable def c2069 : VerifiedNonhalting4 := ⟨c2069M,
  GhostNGram.check_neverHalts c2069M c2069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2069t_closed)⟩
noncomputable def c2070M : Machine 4 := unpackMachine4 1317036677
noncomputable def c2070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f133f3cfc03c70f000c3c3003c0c3c
noncomputable def c2070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fc32ffc4ccdf337c3e
noncomputable def c2070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2070tl c2070tr
noncomputable def c2070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2070t⟩
theorem c2070tl_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tl.values = true := by
  decide +kernel
theorem c2070tr_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070tr.values = true := by
  decide +kernel
theorem c2070t_closed : every (GhostNGram.checkLocal c2070M c2070S 1) c2070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2070tl c2070tr (by decide +kernel) c2070tl_closed c2070tr_closed
noncomputable def c2070 : VerifiedNonhalting4 := ⟨c2070M,
  GhostNGram.check_neverHalts c2070M c2070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2070t_closed)⟩
noncomputable def c2071M : Machine 4 := unpackMachine4 1320236677
noncomputable def c2071tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c70f000c3c3003c0c3c
noncomputable def c2071tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff0f830f3c3fccd3fc7ff13337c32
noncomputable def c2071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2071tl c2071tr
noncomputable def c2071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2071t⟩
theorem c2071tl_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tl.values = true := by
  decide +kernel
theorem c2071tr_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071tr.values = true := by
  decide +kernel
theorem c2071t_closed : every (GhostNGram.checkLocal c2071M c2071S 1) c2071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2071tl c2071tr (by decide +kernel) c2071tl_closed c2071tr_closed
noncomputable def c2071 : VerifiedNonhalting4 := ⟨c2071M,
  GhostNGram.check_neverHalts c2071M c2071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2071t_closed)⟩
noncomputable def c2072M : Machine 4 := unpackMachine4 1323436677
noncomputable def c2072tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f133f3cfc03c70f000c3c3003c0c3c
noncomputable def c2072tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fc32ffc4ccdf337c3e
noncomputable def c2072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2072tl c2072tr
noncomputable def c2072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2072t⟩
theorem c2072tl_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072tl.values = true := by
  decide +kernel
theorem c2072tr_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072tr.values = true := by
  decide +kernel
theorem c2072t_closed : every (GhostNGram.checkLocal c2072M c2072S 1) c2072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2072tl c2072tr (by decide +kernel) c2072tl_closed c2072tr_closed
noncomputable def c2072 : VerifiedNonhalting4 := ⟨c2072M,
  GhostNGram.check_neverHalts c2072M c2072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2072t_closed)⟩
noncomputable def c2073M : Machine 4 := unpackMachine4 1333036677
noncomputable def c2073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f133f3cfc03c70f000c3c3003c0c3c
noncomputable def c2073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fc32ffc4ccdf337c3e
noncomputable def c2073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2073tl c2073tr
noncomputable def c2073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2073t⟩
theorem c2073tl_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tl.values = true := by
  decide +kernel
theorem c2073tr_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073tr.values = true := by
  decide +kernel
theorem c2073t_closed : every (GhostNGram.checkLocal c2073M c2073S 1) c2073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2073tl c2073tr (by decide +kernel) c2073tl_closed c2073tr_closed
noncomputable def c2073 : VerifiedNonhalting4 := ⟨c2073M,
  GhostNGram.check_neverHalts c2073M c2073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2073t_closed)⟩
noncomputable def c2074M : Machine 4 := unpackMachine4 1336236677
noncomputable def c2074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f133f3cfc03c70f000c3c3003c0c3c
noncomputable def c2074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c30f3c3fc32ffc4ccdf337c3e
noncomputable def c2074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2074tl c2074tr
noncomputable def c2074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2074t⟩
theorem c2074tl_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tl.values = true := by
  decide +kernel
theorem c2074tr_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074tr.values = true := by
  decide +kernel
theorem c2074t_closed : every (GhostNGram.checkLocal c2074M c2074S 1) c2074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2074tl c2074tr (by decide +kernel) c2074tl_closed c2074tr_closed
noncomputable def c2074 : VerifiedNonhalting4 := ⟨c2074M,
  GhostNGram.check_neverHalts c2074M c2074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2074t_closed)⟩
noncomputable def c2075M : Machine 4 := unpackMachine4 1339436677
noncomputable def c2075tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff1fff3cfc3ff00f130f03f0cfc00f000c3c30c3c0cfc
noncomputable def c2075tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fffe0ff8ffe0c3fc3e33fbc323337ccd0fcbcfe
noncomputable def c2075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2075tl c2075tr
noncomputable def c2075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2075t⟩
theorem c2075tl_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tl.values = true := by
  decide +kernel
theorem c2075tr_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075tr.values = true := by
  decide +kernel
theorem c2075t_closed : every (GhostNGram.checkLocal c2075M c2075S 1) c2075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2075tl c2075tr (by decide +kernel) c2075tl_closed c2075tr_closed
noncomputable def c2075 : VerifiedNonhalting4 := ⟨c2075M,
  GhostNGram.check_neverHalts c2075M c2075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2075t_closed)⟩
noncomputable def c2076M : Machine 4 := unpackMachine4 1342636677
noncomputable def c2076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc73f1f3f00f1c3c703c30f00f000c3c30c3c0cfc
noncomputable def c2076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfcc3cf0ffc3fc32f0fbccdffc4ccd30c830f
noncomputable def c2076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2076tl c2076tr
noncomputable def c2076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2076t⟩
theorem c2076tl_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tl.values = true := by
  decide +kernel
theorem c2076tr_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076tr.values = true := by
  decide +kernel
theorem c2076t_closed : every (GhostNGram.checkLocal c2076M c2076S 1) c2076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2076tl c2076tr (by decide +kernel) c2076tl_closed c2076tr_closed
noncomputable def c2076 : VerifiedNonhalting4 := ⟨c2076M,
  GhostNGram.check_neverHalts c2076M c2076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2076t_closed)⟩
noncomputable def c2077M : Machine 4 := unpackMachine4 2561836677
noncomputable def c2077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff0c830fcc3f0f13334c3c00c3c3003c7ccd
noncomputable def c2077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2077t⟩
theorem c2077t_closed : every (GhostNGram.checkLocal c2077M c2077S 1) c2077t.values = true := by
  decide +kernel
noncomputable def c2077 : VerifiedNonhalting4 := ⟨c2077M,
  GhostNGram.check_neverHalts c2077M c2077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2077t_closed)⟩
noncomputable def c2078M : Machine 4 := unpackMachine4 3841836677
noncomputable def c2078t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3c0f2c3cb30ff3370f13334c3c00c3c3003c7c32
noncomputable def c2078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2078t⟩
theorem c2078t_closed : every (GhostNGram.checkLocal c2078M c2078S 1) c2078t.values = true := by
  decide +kernel
noncomputable def c2078 : VerifiedNonhalting4 := ⟨c2078M,
  GhostNGram.check_neverHalts c2078M c2078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2078t_closed)⟩
noncomputable def c2079M : Machine 4 := unpackMachine4 5185836677
noncomputable def c2079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3f30f3c3f0c3f0c80c30c3fccdc3c4ccd30f0030f0c003c03c4c32
noncomputable def c2079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2079t⟩
theorem c2079t_closed : every (GhostNGram.checkLocal c2079M c2079S 1) c2079t.values = true := by
  decide +kernel
noncomputable def c2079 : VerifiedNonhalting4 := ⟨c2079M,
  GhostNGram.check_neverHalts c2079M c2079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2079t_closed)⟩
noncomputable def c2080M : Machine 4 := unpackMachine4 5249836677
noncomputable def c2080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccd00340cdc33403103c7c3000c0c3030f30f1
noncomputable def c2080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0fc30c30fcc3cf03fc0c303000f003cc0c0c3
noncomputable def c2080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2080tl c2080tr
noncomputable def c2080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2080t⟩
theorem c2080tl_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tl.values = true := by
  decide +kernel
theorem c2080tr_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080tr.values = true := by
  decide +kernel
theorem c2080t_closed : every (GhostNGram.checkLocal c2080M c2080S 1) c2080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2080tl c2080tr (by decide +kernel) c2080tl_closed c2080tr_closed
noncomputable def c2080 : VerifiedNonhalting4 := ⟨c2080M,
  GhostNGram.check_neverHalts c2080M c2080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2080t_closed)⟩
noncomputable def c2081M : Machine 4 := unpackMachine4 5505836677
noncomputable def c2081tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf10c0f03c3cfcfc3f0f0ff3c3fff00fcc03330fccc00c30000c3f030ff0c3ff30
noncomputable def c2081tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f33f0c330f3330c03033030cc3c33ccc8f0323f0c8f3cd03334fccd3ff34ff32
noncomputable def c2081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2081tl c2081tr
noncomputable def c2081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2081t⟩
theorem c2081tl_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tl.values = true := by
  decide +kernel
theorem c2081tr_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081tr.values = true := by
  decide +kernel
theorem c2081t_closed : every (GhostNGram.checkLocal c2081M c2081S 2) c2081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2081tl c2081tr (by decide +kernel) c2081tl_closed c2081tr_closed
noncomputable def c2081 : VerifiedNonhalting4 := ⟨c2081M,
  GhostNGram.check_neverHalts c2081M c2081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2081t_closed)⟩
noncomputable def c2082M : Machine 4 := unpackMachine4 5633836677
noncomputable def c2082tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccd0cf3400f10ffc0303c3c334f0f03f3c03330000c3f0300fcc033f0
noncomputable def c2082tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c0f0f3330c03c303f0c030303c0c33323c0c80c3203cc8c0c3
noncomputable def c2082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2082tl c2082tr
noncomputable def c2082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2082t⟩
theorem c2082tl_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082tl.values = true := by
  decide +kernel
theorem c2082tr_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082tr.values = true := by
  decide +kernel
theorem c2082t_closed : every (GhostNGram.checkLocal c2082M c2082S 2) c2082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2082tl c2082tr (by decide +kernel) c2082tl_closed c2082tr_closed
noncomputable def c2082 : VerifiedNonhalting4 := ⟨c2082M,
  GhostNGram.check_neverHalts c2082M c2082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2082t_closed)⟩
noncomputable def c2083M : Machine 4 := unpackMachine4 5825836677
noncomputable def c2083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f0c3c0f3c3cf30ff3370f13334c3c00c3c3003c7c32
noncomputable def c2083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2083t⟩
theorem c2083t_closed : every (GhostNGram.checkLocal c2083M c2083S 1) c2083t.values = true := by
  decide +kernel
noncomputable def c2083 : VerifiedNonhalting4 := ⟨c2083M,
  GhostNGram.check_neverHalts c2083M c2083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2083t_closed)⟩
noncomputable def c2084M : Machine 4 := unpackMachine4 5889836677
noncomputable def c2084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdc3c4c0d3334c3100c3c3030f00f1
noncomputable def c2084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3c00f00cc0f3c3cf00f
noncomputable def c2084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2084tl c2084tr
noncomputable def c2084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2084t⟩
theorem c2084tl_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tl.values = true := by
  decide +kernel
theorem c2084tr_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084tr.values = true := by
  decide +kernel
theorem c2084t_closed : every (GhostNGram.checkLocal c2084M c2084S 1) c2084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2084tl c2084tr (by decide +kernel) c2084tl_closed c2084tr_closed
noncomputable def c2084 : VerifiedNonhalting4 := ⟨c2084M,
  GhostNGram.check_neverHalts c2084M c2084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2084t_closed)⟩
noncomputable def c2085M : Machine 4 := unpackMachine4 7681836677
noncomputable def c2085tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30f3fff00c0f3f3f0ff3c0f3f03ffc3f0f0ffcc0f0f0ff0c00030fc0c00c30fccc0fcf0
noncomputable def c2085tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c330f03c3c3f320ccc8f3323fcc8f0320ff34ffcd0cf3400f13c334fccd3cf34fc32
noncomputable def c2085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15420) c2085tl c2085tr
noncomputable def c2085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2085t⟩
theorem c2085tl_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085tl.values = true := by
  decide +kernel
theorem c2085tr_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085tr.values = true := by
  decide +kernel
theorem c2085t_closed : every (GhostNGram.checkLocal c2085M c2085S 2) c2085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15420) c2085tl c2085tr (by decide +kernel) c2085tl_closed c2085tr_closed
noncomputable def c2085 : VerifiedNonhalting4 := ⟨c2085M,
  GhostNGram.check_neverHalts c2085M c2085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2085t_closed)⟩
noncomputable def c2086M : Machine 4 := unpackMachine4 9025836677
noncomputable def c2086tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f03c3cff3c3f3f0fffc3f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c2086tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3ccc8ff320000cffcd3c0c8fccd03034f0cd3cf34fc32
noncomputable def c2086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2086tl c2086tr
noncomputable def c2086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2086t⟩
theorem c2086tl_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tl.values = true := by
  decide +kernel
theorem c2086tr_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086tr.values = true := by
  decide +kernel
theorem c2086t_closed : every (GhostNGram.checkLocal c2086M c2086S 2) c2086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2086tl c2086tr (by decide +kernel) c2086tl_closed c2086tr_closed
noncomputable def c2086 : VerifiedNonhalting4 := ⟨c2086M,
  GhostNGram.check_neverHalts c2086M c2086S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2086t_closed)⟩
noncomputable def c2087M : Machine 4 := unpackMachine4 9089836677
noncomputable def c2087tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26b98074cb0022346532c00888074cb005a201d32c22b98074cb0000a00016322b9800058c00000000600ab380001809ace00006026b9800058c
noncomputable def c2087tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5a3465179016880745e48ae601d17926b980745e405a34cd32c22b9d334cb08ae746532c26b9d194cb002234cd32c26b9d334cb0
noncomputable def c2087tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 96856526000) c2087tlll c2087tllr
noncomputable def c2087tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c3a322e40558003a1d5cd6000e8740040e8c8b99ae74cd179000000032819ae74651790168d3345e48ae74cd17900000e8c715
noncomputable def c2087tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2c3a65d1400b328c745002d9a31d140040e99745002c3a662e400b32998b9002cca322e4004668c8b9002d9a322e400b66998b9
noncomputable def c2087tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1126746297) c2087tlrl c2087tlrr
noncomputable def c2087tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386342528484) c2087tll c2087tlr
noncomputable def c2087trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d158e99a4d5cd63a66935735b28ca4db4579a32935735e68ca4db4563a329357358e8ca4d002cca65d140046699745002d9a65d16d15b28ca4d
noncomputable def c2087trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xb456ca3274973580039d2b4563a327497358e8c9d201560000e0973580003825cd6ca66936d15e699a4d5cd79a66936d1580039d2
noncomputable def c2087trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3098200873549) c2087trll c2087trlr
noncomputable def c2087trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x14cbac8ed15e6999d25cd79a66748000518e4035cd63a6674ad15b2999d2b4579a32749735e68c9d2b4563a66749735b2999d2
noncomputable def c2087trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x14cbad6e2b9d33462f9ae74cd18bc000518eb5b8ae746518be6b9d19462f8ae601d18be6b9807462f05a346518bc168d33462f
noncomputable def c2087trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671565359) c2087trrl c2087trrr
noncomputable def c2087tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594962266578) c2087trl c2087trr
noncomputable def c2087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1126799173) c2087tl c2087tr
noncomputable def c2087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19a6594c8e99a669465003a668c65183a300018000), (unpackWindows 10 3 5 0xb4d738ae60b45735da2b015600200028000), c2087t⟩
theorem c2087tlll_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tlll.values = true := by
  decide +kernel
theorem c2087tllr_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tllr.values = true := by
  decide +kernel
theorem c2087tll_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 96856526000) c2087tlll c2087tllr (by decide +kernel) c2087tlll_closed c2087tllr_closed
theorem c2087tlrl_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tlrl.values = true := by
  decide +kernel
theorem c2087tlrr_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tlrr.values = true := by
  decide +kernel
theorem c2087tlr_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1126746297) c2087tlrl c2087tlrr (by decide +kernel) c2087tlrl_closed c2087tlrr_closed
theorem c2087tl_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386342528484) c2087tll c2087tlr (by decide +kernel) c2087tll_closed c2087tlr_closed
theorem c2087trll_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087trll.values = true := by
  decide +kernel
theorem c2087trlr_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087trlr.values = true := by
  decide +kernel
theorem c2087trl_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3098200873549) c2087trll c2087trlr (by decide +kernel) c2087trll_closed c2087trlr_closed
theorem c2087trrl_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087trrl.values = true := by
  decide +kernel
theorem c2087trrr_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087trrr.values = true := by
  decide +kernel
theorem c2087trr_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671565359) c2087trrl c2087trrr (by decide +kernel) c2087trrl_closed c2087trrr_closed
theorem c2087tr_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594962266578) c2087trl c2087trr (by decide +kernel) c2087trl_closed c2087trr_closed
theorem c2087t_closed : every (GhostNGram.checkLocal c2087M c2087S 2) c2087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1126799173) c2087tl c2087tr (by decide +kernel) c2087tl_closed c2087tr_closed
noncomputable def c2087 : VerifiedNonhalting4 := ⟨c2087M,
  GhostNGram.check_neverHalts c2087M c2087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2087t_closed)⟩
noncomputable def c2088M : Machine 4 := unpackMachine4 9153836677
noncomputable def c2088tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ae3264aec22b88072bb0052201caec0088c992bb0000a00016322b8800058c00000000600ab380001808ace00006000888072bb0
noncomputable def c2088tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x148caf25dc8ae32649770148c9925dc8ae32bc97722b880725dc02232bcaec22b8caf2bb005232bcaec014880725dc
noncomputable def c2088tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88258194352) c2088tlll c2088tllr
noncomputable def c2088tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x28c93251400a0e4c9455c56c932516915b24c945a456000e4757158e4c94500003931c54055800391d5c56000e4769158e4c945
noncomputable def c2088tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2915b2579450028395e51400432579455c56c95e5157158e57945a457793251400a5e4c9450010395e5169158e57945
noncomputable def c2088tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586418207045) c2088tlrl c2088tlrr
noncomputable def c2088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2088tll c2088tlr
noncomputable def c2088trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5c56000e3280040e4c8ba0010c9322e80045e4c8ba0029795e51405580003820011795e515715de57945a457795e5157158000382
noncomputable def c2088trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa5e4c8ca0028c932329715de4c8caa4577932329715b24c8ca5c56393232a9158e4c8ca0028393232a915b24c8ca
noncomputable def c2088trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2823269923018) c2088trll c2088trlr
noncomputable def c2088trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x498e4035c57795e32a915de578ca0029795e32a915b2578caa456395e32800a0e578ca5c56c95e32800a32578ca
noncomputable def c2088trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4af2a538ae32bc98bc148caf262f0001264a94e2b8c99262f000a01c98be2b8807262f052201c98bc148c99262f
noncomputable def c2088trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78588451) c2088trrl c2088trrr
noncomputable def c2088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586334365898) c2088trl c2088trr
noncomputable def c2088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2737142085) c2088tl c2088tr
noncomputable def c2088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1795d92b8e5795e526480395e4c649839300018000), (unpackWindows 9 3 5 0x14052315c6915ae2b015600200028000), c2088t⟩
theorem c2088tlll_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tlll.values = true := by
  decide +kernel
theorem c2088tllr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tllr.values = true := by
  decide +kernel
theorem c2088tll_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88258194352) c2088tlll c2088tllr (by decide +kernel) c2088tlll_closed c2088tllr_closed
theorem c2088tlrl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tlrl.values = true := by
  decide +kernel
theorem c2088tlrr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tlrr.values = true := by
  decide +kernel
theorem c2088tlr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586418207045) c2088tlrl c2088tlrr (by decide +kernel) c2088tlrl_closed c2088tlrr_closed
theorem c2088tl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2088tll c2088tlr (by decide +kernel) c2088tll_closed c2088tlr_closed
theorem c2088trll_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trll.values = true := by
  decide +kernel
theorem c2088trlr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trlr.values = true := by
  decide +kernel
theorem c2088trl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2823269923018) c2088trll c2088trlr (by decide +kernel) c2088trll_closed c2088trlr_closed
theorem c2088trrl_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trrl.values = true := by
  decide +kernel
theorem c2088trrr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trrr.values = true := by
  decide +kernel
theorem c2088trr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78588451) c2088trrl c2088trrr (by decide +kernel) c2088trrl_closed c2088trrr_closed
theorem c2088tr_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586334365898) c2088trl c2088trr (by decide +kernel) c2088trl_closed c2088trr_closed
theorem c2088t_closed : every (GhostNGram.checkLocal c2088M c2088S 2) c2088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2737142085) c2088tl c2088tr (by decide +kernel) c2088tl_closed c2088tr_closed
noncomputable def c2088 : VerifiedNonhalting4 := ⟨c2088M,
  GhostNGram.check_neverHalts c2088M c2088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2088t_closed)⟩
noncomputable def c2089M : Machine 4 := unpackMachine4 9345836677
noncomputable def c2089tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f000f1fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c2089tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cf3323fcc800033ff34f0323c334fccd3cf34fc32
noncomputable def c2089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c2089tl c2089tr
noncomputable def c2089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2089t⟩
theorem c2089tl_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tl.values = true := by
  decide +kernel
theorem c2089tr_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089tr.values = true := by
  decide +kernel
theorem c2089t_closed : every (GhostNGram.checkLocal c2089M c2089S 2) c2089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c2089tl c2089tr (by decide +kernel) c2089tl_closed c2089tr_closed
noncomputable def c2089 : VerifiedNonhalting4 := ⟨c2089M,
  GhostNGram.check_neverHalts c2089M c2089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2089t_closed)⟩
noncomputable def c2090M : Machine 4 := unpackMachine4 9473836677
noncomputable def c2090tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c4303c0f0f3f3f0fc3c3fcf0fffc03f300ccc3f3300f0c000300c0c3f030ff0c3ff30
noncomputable def c2090tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c03030cc3cff323f0c8f3320000cf0323ff3400323f33400cd3c3340ccd3cf340c32
noncomputable def c2090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c2090tl c2090tr
noncomputable def c2090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2090t⟩
theorem c2090tl_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tl.values = true := by
  decide +kernel
theorem c2090tr_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090tr.values = true := by
  decide +kernel
theorem c2090t_closed : every (GhostNGram.checkLocal c2090M c2090S 2) c2090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c2090tl c2090tr (by decide +kernel) c2090tl_closed c2090tr_closed
noncomputable def c2090 : VerifiedNonhalting4 := ⟨c2090M,
  GhostNGram.check_neverHalts c2090M c2090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2090t_closed)⟩
noncomputable def c2091M : Machine 4 := unpackMachine4 9729836677
noncomputable def c2091tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x8ae746532c22b98074cb09ae601d32c0098d194cb0000a00016326b9800058c00000000600ab380001809ace00006000988074cb0
noncomputable def c2091tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26b980745e402634639790098d32e5e48ae601d1790002d18ecd802634cd32c22b9d334cb09ae74cd32c0002d32ecd8
noncomputable def c2091tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2661220437168) c2091tlll c2091tllr
noncomputable def c2091tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x156000e8740000e8c7150000c765c5400065d97150000000ca0400031d62819ae746517922b9d3345e49ae74cd179000065d6281
noncomputable def c2091tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x4b2997450012ca31d14004e68c74500123a65d14004b1d98b900123a322e4004b28c8b900139a322e4004e5d98b9
noncomputable def c2091tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594909276701) c2091tlrl c2091tlrr
noncomputable def c2091tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2386342528484) c2091tll c2091tlr
noncomputable def c2091trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x5cd6ca669353158e99a4d5cd63a66935315b299a4d5cd6ca32935315e68ca4d4c563a329357358e8ca4d4c56ca32935735e68ca4d
noncomputable def c2091trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1315e6999ba4c579a326e93158e999ba4c56ca666e93158e8c9ba5cd79a6693405580003825cd60000e09315b28c9ba
noncomputable def c2091trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311549004365) c2091trll c2091trlr
noncomputable def c2091trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x518eb275cd79a66748000518e4830000ecb920d7358e999d25cd63a32749735b28c9d25cd79a32749735b2999d2
noncomputable def c2091trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26b9d33462f9ae746518bc098d33462f8ae74cd18bc098d19462f000a01d18be2b9807462f9ae601d18be2b9d19462f
noncomputable def c2091trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87223079) c2091trrl c2091trrr
noncomputable def c2091tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1594909276626) c2091trl c2091trr
noncomputable def c2091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1315542853) c2091tl c2091tr
noncomputable def c2091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x19a6594c8e99cbb2c76699a519400e94cba8c7668c65183a300018000), (unpackWindows 9 3 5 0x4d738ae604c5735a62b015600240028000), c2091t⟩
theorem c2091tlll_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tlll.values = true := by
  decide +kernel
theorem c2091tllr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tllr.values = true := by
  decide +kernel
theorem c2091tll_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2661220437168) c2091tlll c2091tllr (by decide +kernel) c2091tlll_closed c2091tllr_closed
theorem c2091tlrl_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tlrl.values = true := by
  decide +kernel
theorem c2091tlrr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tlrr.values = true := by
  decide +kernel
theorem c2091tlr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594909276701) c2091tlrl c2091tlrr (by decide +kernel) c2091tlrl_closed c2091tlrr_closed
theorem c2091tl_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2386342528484) c2091tll c2091tlr (by decide +kernel) c2091tll_closed c2091tlr_closed
theorem c2091trll_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091trll.values = true := by
  decide +kernel
theorem c2091trlr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091trlr.values = true := by
  decide +kernel
theorem c2091trl_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311549004365) c2091trll c2091trlr (by decide +kernel) c2091trll_closed c2091trlr_closed
theorem c2091trrl_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091trrl.values = true := by
  decide +kernel
theorem c2091trrr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091trrr.values = true := by
  decide +kernel
theorem c2091trr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87223079) c2091trrl c2091trrr (by decide +kernel) c2091trrl_closed c2091trrr_closed
theorem c2091tr_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1594909276626) c2091trl c2091trr (by decide +kernel) c2091trl_closed c2091trr_closed
theorem c2091t_closed : every (GhostNGram.checkLocal c2091M c2091S 2) c2091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1315542853) c2091tl c2091tr (by decide +kernel) c2091tl_closed c2091tr_closed
noncomputable def c2091 : VerifiedNonhalting4 := ⟨c2091M,
  GhostNGram.check_neverHalts c2091M c2091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2091t_closed)⟩
noncomputable def c2092M : Machine 4 := unpackMachine4 9793836677
noncomputable def c2092tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22b8c992bb0026201caec22b88072bb00263264aec0002800058c00000000600ab380001808ace00006022b8800058c
noncomputable def c2092tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22b8caf25dc026326497722b8c9925dc02632bc977009880725dc8ae32bcaec0002c992bd0000b2bcaf422b880725dc
noncomputable def c2092tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41014995888) c2092tlll c2092tllr
noncomputable def c2092tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x48e4c9450156000e475315800391d5c56000e47400032577150000c950a040005e5428100003931c540005e57715
noncomputable def c2092tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x13158e579454c577932515715de4c9450012395e515715b24c9455c563932514004b24c9454c56c932514004de4c945
noncomputable def c2092tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311456414021) c2092tlrl c2092tlrr
noncomputable def c2092tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c2092tll c2092tlr
noncomputable def c2092trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x48e4c8ba5c57795e51405580003825c560000e08004de579450012c95e515315b2579455c56c95e515315de57945
noncomputable def c2092trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1315b24c8ca5c56000e3293158e4c8ca5c563932328004de578ba001379322e80048e578ba0012c95e2e931580038ca
noncomputable def c2092trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1260701882) c2092trll c2092trlr
noncomputable def c2092trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x498e4835c56c95e329315de578ca5c57795e3297158e578ca4c577932329715de4c8ca4c56395e329315b2578ca
noncomputable def c2092trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x22b8caf262f026326498be2b8c99262f02632bc98bc098807262f0001264a89c0004af2a27000a01c98be2b8807262f
noncomputable def c2092trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 78570627) c2092trrl c2092trrr
noncomputable def c2092tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586372069578) c2092trl c2092trr
noncomputable def c2092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586334366021) c2092tl c2092tr
noncomputable def c2092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1795d92b8e5795e526480395e4c649839300018000), (unpackWindows 8 3 5 0x8ae204c5715a62b015600240028000), c2092t⟩
theorem c2092tlll_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tlll.values = true := by
  decide +kernel
theorem c2092tllr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tllr.values = true := by
  decide +kernel
theorem c2092tll_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41014995888) c2092tlll c2092tllr (by decide +kernel) c2092tlll_closed c2092tllr_closed
theorem c2092tlrl_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tlrl.values = true := by
  decide +kernel
theorem c2092tlrr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tlrr.values = true := by
  decide +kernel
theorem c2092tlr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311456414021) c2092tlrl c2092tlrr (by decide +kernel) c2092tlrl_closed c2092tlrr_closed
theorem c2092tl_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c2092tll c2092tlr (by decide +kernel) c2092tll_closed c2092tlr_closed
theorem c2092trll_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092trll.values = true := by
  decide +kernel
theorem c2092trlr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092trlr.values = true := by
  decide +kernel
theorem c2092trl_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1260701882) c2092trll c2092trlr (by decide +kernel) c2092trll_closed c2092trlr_closed
theorem c2092trrl_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092trrl.values = true := by
  decide +kernel
theorem c2092trrr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092trrr.values = true := by
  decide +kernel
theorem c2092trr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 78570627) c2092trrl c2092trrr (by decide +kernel) c2092trrl_closed c2092trrr_closed
theorem c2092tr_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586372069578) c2092trl c2092trr (by decide +kernel) c2092trl_closed c2092trr_closed
theorem c2092t_closed : every (GhostNGram.checkLocal c2092M c2092S 2) c2092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586334366021) c2092tl c2092tr (by decide +kernel) c2092tl_closed c2092tr_closed
noncomputable def c2092 : VerifiedNonhalting4 := ⟨c2092M,
  GhostNGram.check_neverHalts c2092M c2092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2092t_closed)⟩
noncomputable def c2093M : Machine 4 := unpackMachine4 10049836677
noncomputable def c2093tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f000f1fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c2093tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cf3323fcc800333ff34f0323c334fccd3cf34fc32
noncomputable def c2093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c2093tl c2093tr
noncomputable def c2093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2093t⟩
theorem c2093tl_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tl.values = true := by
  decide +kernel
theorem c2093tr_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093tr.values = true := by
  decide +kernel
theorem c2093t_closed : every (GhostNGram.checkLocal c2093M c2093S 2) c2093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c2093tl c2093tr (by decide +kernel) c2093tl_closed c2093tr_closed
noncomputable def c2093 : VerifiedNonhalting4 := ⟨c2093M,
  GhostNGram.check_neverHalts c2093M c2093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2093t_closed)⟩
noncomputable def c2094M : Machine 4 := unpackMachine4 10113836677
noncomputable def c2094tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f000f1fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c2094tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3fcc800f2000ccf0323f0c8f3cd3c334fccd3ff34f332
noncomputable def c2094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3085) c2094tl c2094tr
noncomputable def c2094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2094t⟩
theorem c2094tl_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tl.values = true := by
  decide +kernel
theorem c2094tr_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094tr.values = true := by
  decide +kernel
theorem c2094t_closed : every (GhostNGram.checkLocal c2094M c2094S 2) c2094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3085) c2094tl c2094tr (by decide +kernel) c2094tl_closed c2094tr_closed
noncomputable def c2094 : VerifiedNonhalting4 := ⟨c2094M,
  GhostNGram.check_neverHalts c2094M c2094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2094t_closed)⟩
noncomputable def c2095M : Machine 4 := unpackMachine4 10245036677
noncomputable def c2095tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf3c4fcf1003c4f33cfccf00cf1fc0f3c3300c0f00330000c3f03030cc0333c
noncomputable def c2095tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf30ffcc3ffc0e0f038fc0e0cc3cf0f2fc3c8f0323c337f0cdfc0c80c0e
noncomputable def c2095t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261361) c2095tl c2095tr
noncomputable def c2095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c2095t⟩
theorem c2095tl_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095tl.values = true := by
  decide +kernel
theorem c2095tr_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095tr.values = true := by
  decide +kernel
theorem c2095t_closed : every (GhostNGram.checkLocal c2095M c2095S 2) c2095t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261361) c2095tl c2095tr (by decide +kernel) c2095tl_closed c2095tr_closed
noncomputable def c2095 : VerifiedNonhalting4 := ⟨c2095M,
  GhostNGram.check_neverHalts c2095M c2095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2095t_closed)⟩
noncomputable def c2096M : Machine 4 := unpackMachine4 10261036677
noncomputable def c2096tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c0f0f3fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c2096tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cf3323fcc80c0e3ff34f0323c334fccd3cf34fc32
noncomputable def c2096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2096tl c2096tr
noncomputable def c2096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2096t⟩
theorem c2096tl_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096tl.values = true := by
  decide +kernel
theorem c2096tr_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096tr.values = true := by
  decide +kernel
theorem c2096t_closed : every (GhostNGram.checkLocal c2096M c2096S 2) c2096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2096tl c2096tr (by decide +kernel) c2096tl_closed c2096tr_closed
noncomputable def c2096 : VerifiedNonhalting4 := ⟨c2096M,
  GhostNGram.check_neverHalts c2096M c2096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2096t_closed)⟩
noncomputable def c2097M : Machine 4 := unpackMachine4 10293036677
noncomputable def c2097tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf10c3f03cfc0c0f3f3f0fffc03c3cfc3c3ff30003c3fc30000c3f030fccc3fcf0
noncomputable def c2097tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0f3fcf8330f3f0f8f03e030f8f33e3ccc8f0323f0c8f3cd3c334fccd3ff34ff32
noncomputable def c2097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2097tl c2097tr
noncomputable def c2097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2097t⟩
theorem c2097tl_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tl.values = true := by
  decide +kernel
theorem c2097tr_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097tr.values = true := by
  decide +kernel
theorem c2097t_closed : every (GhostNGram.checkLocal c2097M c2097S 2) c2097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2097tl c2097tr (by decide +kernel) c2097tl_closed c2097tr_closed
noncomputable def c2097 : VerifiedNonhalting4 := ⟨c2097M,
  GhostNGram.check_neverHalts c2097M c2097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2097t_closed)⟩
noncomputable def c2098M : Machine 4 := unpackMachine4 10296236677
noncomputable def c2098tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303c0f0f3fcf0fcfc3fff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c2098tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cf3323fcc80c3e3ff34f0323c334fccd3cf34fc32
noncomputable def c2098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2098tl c2098tr
noncomputable def c2098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2098t⟩
theorem c2098tl_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098tl.values = true := by
  decide +kernel
theorem c2098tr_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098tr.values = true := by
  decide +kernel
theorem c2098t_closed : every (GhostNGram.checkLocal c2098M c2098S 2) c2098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2098tl c2098tr (by decide +kernel) c2098tl_closed c2098tr_closed
noncomputable def c2098 : VerifiedNonhalting4 := ⟨c2098M,
  GhostNGram.check_neverHalts c2098M c2098S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2098t_closed)⟩
noncomputable def c2099M : Machine 4 := unpackMachine4 10299436677
noncomputable def c2099tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f000f1fcfc3fff00c0f3ff30fc3c3fc30000c3f030fccc3fcf0
noncomputable def c2099tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3cff32003c80c3e3c0c8fc323f334f3cd3ff34f332
noncomputable def c2099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2099tl c2099tr
noncomputable def c2099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2099t⟩
theorem c2099tl_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tl.values = true := by
  decide +kernel
theorem c2099tr_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099tr.values = true := by
  decide +kernel
theorem c2099t_closed : every (GhostNGram.checkLocal c2099M c2099S 2) c2099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2099tl c2099tr (by decide +kernel) c2099tl_closed c2099tr_closed
noncomputable def c2099 : VerifiedNonhalting4 := ⟨c2099M,
  GhostNGram.check_neverHalts c2099M c2099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2099t_closed)⟩
noncomputable def c2100M : Machine 4 := unpackMachine4 11585836677
noncomputable def c2100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f03c3cff3c3f3f0fffc3f330ffcc00c30000c3f030ff0c3f0f0
noncomputable def c2100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0f3fcc800030303cf0323f0c8f3cd3c334fccd3ff34f332
noncomputable def c2100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2100tl c2100tr
noncomputable def c2100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2100t⟩
theorem c2100tl_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tl.values = true := by
  decide +kernel
theorem c2100tr_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100tr.values = true := by
  decide +kernel
theorem c2100t_closed : every (GhostNGram.checkLocal c2100M c2100S 2) c2100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2100tl c2100tr (by decide +kernel) c2100tl_closed c2100tr_closed
noncomputable def c2100 : VerifiedNonhalting4 := ⟨c2100M,
  GhostNGram.check_neverHalts c2100M c2100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2100t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
