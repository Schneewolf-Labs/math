import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part181
noncomputable def c935M : Machine 4 := unpackMachine4 14139509497
noncomputable def c935tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xbd6e3cb6bb0f5b80038e4bd6e000e390f5b8f2daec000e0026af00038f2dacc00000000602f1580001803d6e0000600003b76dacc
noncomputable def c935tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3cb66780006db3382000a0001238000000979601ea000f374000012f382bd6eddb6bb00000003281ade2000f2b400065b3382
noncomputable def c935tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055412116204) c935tll c935tlr
noncomputable def c935trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1ea3cb7778003edbb6d63d6fb6edb5af5bedbb6d6000f96edb58f5be5bb6d63d6e01e5b1af5b80796c6000e01e5b5af5be5bb6d6
noncomputable def c935trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xadebb6eeedc07ae5bbbb7adeb96eeedc07aedbbbb701ea0002e9c07a8079bb701eaddb777ab7ab76dddeade2000163eb7a8079bb7
noncomputable def c935tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2987836759518) c935trl c935trr
noncomputable def c935t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58120606) c935tl c935tr
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdb7796ec03cb76d1e5a00240018000), (unpackWindows 7 3 5 0x17adcf5bd6f501eb5bc40038000), c935t⟩
theorem c935tll_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tll.values = true := by
  decide +kernel
theorem c935tlr_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tlr.values = true := by
  decide +kernel
theorem c935tl_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055412116204) c935tll c935tlr (by decide +kernel) c935tll_closed c935tlr_closed
theorem c935trl_closed : every (GhostNGram.checkLocal c935M c935S 2) c935trl.values = true := by
  decide +kernel
theorem c935trr_closed : every (GhostNGram.checkLocal c935M c935S 2) c935trr.values = true := by
  decide +kernel
theorem c935tr_closed : every (GhostNGram.checkLocal c935M c935S 2) c935tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2987836759518) c935trl c935trr (by decide +kernel) c935trl_closed c935trr_closed
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 2) c935t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58120606) c935tl c935tr (by decide +kernel) c935tl_closed c935tr_closed
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 14139517497
noncomputable def c936t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fcc3e03f83fff3f40f133f4cfc00c3c30f3f03f2
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c936t⟩
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  decide +kernel
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 15419381497
noncomputable def c937tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33340f1c3c700df3f003100c3c3033f3c31
noncomputable def c937tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc3e03fb0fecfc8ff230cbc320fcbff2
noncomputable def c937t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c937tl c937tr
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c937t⟩
theorem c937tl_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tl.values = true := by
  decide +kernel
theorem c937tr_closed : every (GhostNGram.checkLocal c937M c937S 1) c937tr.values = true := by
  decide +kernel
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c937tl c937tr (by decide +kernel) c937tl_closed c937tr_closed
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 15419397497
noncomputable def c938tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340f1c3c4ccdf3f0c3100c3c3033f3c31
noncomputable def c938tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03fb0fec0ffff20fcb3f23fc8c3e
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c938t⟩
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  decide +kernel
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 15419421497
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x118d18540006a346150001a550a04000000328100011a30a04f7c80746150166cd46340059c6318d00167a8c6340059d19a8a8000000006032538000180000e0026ef0f7c8000281
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xacd2a74807b8000ca7000b18d26c8002800048e00000025e58002ea349b2be4a0000e08003d19a55d01ee3a33594002ea31a4d0000cd2a874002c631a4d000acd46934000012f382
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3269141215773) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xa335a8d231a007466a3a8c63188e8c669400240018000), (unpackWindows 6 3 5 0xf7c80f7000f7c940028000), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 2) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 2) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3269141215773) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 15419429497
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x65713829dca0000e08000012d3823ceeda52994f3b8dcda653ceee6d2994f3bd294a650000000ca04003d32b9c43cee0000a0400380099b400000000602e538000180000edcae712772800371d
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x79d299baf01e6e6e6ebc079b699baf01e74a53378079b9b4cde01e6da533780798000ba7000f4a65738003b9b95ce000eda65738000372b89e00000025a58f3b806e69600014cae2780798dcdcde
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089806) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 13 3 5 0x52996d32e6e694a3694736801b86e6d32b6e5600240018000), (unpackWindows 5 3 5 0x1e7701e6001e7728000), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 2) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 2) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089806) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 15419437497
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32f337fcdf034ff1ffc4ccd33c7c3103c4cfc00c3c303ff3cf1
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cfcc3ff0fcf3f3ffbcfe0ff80fe30fbc3e33fbffe
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 15419461497
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfef0fc3f2f3f7c3230f80f1f0f4cfc00c3c30f0c4cfd
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 15419469497
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdf0cbc3d33f7cfd3ff3c3100c3c3033f00f1
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffefffbc3f33fbcfe30fbc3e03f83fe
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 15419477497
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fbc3ff0c83f230f80f133f4cfc00c3c30f0c7cfd
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 15419493497
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c7cfc00c3c3033f03fc
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cff03fbc3f33fc3f233f7cfdf0c8c3e
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 15419501497
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff43f1f0f4cfd3ff3c3100c3c3033f00f1
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffc3fe3ffbc3f30f80fefff7c320fc8cfe
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 15419509497
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffdf0cbc3d33f7cfd3ff3c3100c3c3033f00f1
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffffef0ffcfff3f83fe30f80fe33f8ffe
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 15419517497
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff03f83f230fbc3ff3f40f133f4cfc00c3c30f0c7c32
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 16699381497
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3370f1c034ccdf3f003100c3c3033f00f1
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30f80fec3f8ff2f0c83f2cfcbff2
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 16699397497
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf337cfc00c3c3033f00f1
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f03fb0fec0ffff20fcb3f23fc8c3e
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 16699421497
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6a346153df2000e87400069542810000000ca04000468c281000118d1854059c6318d00167a8c63400598e9a8a800000000602f938000180000e0026ef0059d3518d0
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2d34a9d201ee000329c002c6349b2000a00012380000009796000ba8d26c807b8074d653df20000e08002d351a4d000b18c6934002ea31a4d000e3a69574000012f382
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 87337501) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x3a6b51a463400e94d47518c631a69400240018000), (unpackWindows 5 3 5 0x1ef901ee001c0028000), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 2) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 2) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 87337501) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 16699429497
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xecae278000572b89e000a0001238000012d382000195c4e0800000096963cee000dc74003d72b9c40000000ca0400380099b4000000006027738000180000eecae710f3b8000382
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1e6eae6ebc079d6b9baf01e60002e9cf3bbab5ae63cef5ad6b980798dd9baf3cee01bab98079bab5cde01e75ad7378079806ecde000eeae5738003d6b95ce01e63757378f3b8dd5ae6
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 954045902) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xad72eae46ecd6b5756a3754037572b765600240018000), (unpackWindows 4 3 5 0x3cee03cc0038000), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 2) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 2) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 954045902) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 16699461497
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfef0fc3f2f3f7c3230f80f1f0f4cfc00c3c30f0c4cfd
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 16699469497
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcfdf0c83f23ff00f100c3c3033f0cfd
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffffbc3ff3fc3fe03f8cfef3f8ffe
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 1) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 16699477497
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfef0ffc320fc8c3e03c4cfd00c3c3033f3cfd
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 16699493497
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc8c3e33f7cfdf0c8ffcfff0cfc00c3c300ff00f1
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffc3f33ffcff0ff8ffe03f8cfef3fbffe
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 16699501497
noncomputable def c957tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff7c32f3f43fd3ff40f10fc4cfc00c3c303ff0cfd
noncomputable def c957tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfffffcffefffbc3f33fbcfe30fbc3e03f83fe
noncomputable def c957t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c957tl c957tr
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c957t⟩
theorem c957tl_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tl.values = true := by
  decide +kernel
theorem c957tr_closed : every (GhostNGram.checkLocal c957M c957S 1) c957tr.values = true := by
  decide +kernel
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c957tl c957tr (by decide +kernel) c957tl_closed c957tr_closed
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 16699509497
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcfdf0c83f23ff00f100c3c3033f0cfd
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffffbc3ff3fc3fe03f8cfef3f8ffe
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 16699517497
noncomputable def c959tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0fbcfdf0c83f23ff00f100c3c3033f0cfd
noncomputable def c959tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff3ffbffe33fbcfe0ffbc3f
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c959t⟩
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tl.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 1) c959tr.values = true := by
  decide +kernel
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 20539365497
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c3f30f80fe03c403033f03f2
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 21819381497
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccd03c70f1c037cfc00c3c3033f0031
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3f30f80fec3f8ff230c83f2cfcbff2
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 1) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 21819397497
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ef0f8ccd3f343f203c4cf100c0cfc3ff0ff1
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ffffffc3fc3ffcff3ffbffe33fbcfe0ffb03f
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 21819421497
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30d3334ffc00c40f1f3c3ff000c3c30fcc0cfc
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc3ffcffcff30f8f3e30c8f320fc80fe
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 21819437497
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ffcfcf3e03fbc3f33343f200c0cfc03c4c3e
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 21819461497
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfef0fc3f2f3f7c3230f80f1f0f4cfc00c3c30f0c4cfd
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 21819469497
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3ff43f230f80f100c0cfc3ff0cfd
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fcffe33fbcfe0ffbffe
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 21819477497
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcc3e03f8cfd00c0cfc03c43f2
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 21819493497
noncomputable def c968tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff43f133f43fd0ff0ffc00c03f033f00f1
noncomputable def c968tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffccfff3fcfff0ff8ffe30f80fe33fbc3f
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c968t⟩
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tl.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tr.values = true := by
  decide +kernel
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 21819501497
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ff4cfd0ff40f100c0cfc3ff03f1
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffc3ff3fc3fe30f80fe33f8ffe
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 21819509497
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffc3fe30f80fef0fccfd3ff4ffc00c0cfc03c43f2
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 21819517497
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cfd3ff40f100c0cfc3ff03f1
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff0ffcffe03f8cfe0ffbc3f
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 23099365497
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcffe33f83fef0fc3f230f8ffc00c0cfc03c40fe
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 24571365497
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fc3c3f0ffcff03f83f230f8ffc00c0cfc03c43fe
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 24763365497
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf83f230f8ffc00c033033f00f1
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0f0fc3ffcffcff
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 24827365497
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfe03f0c3ff200fc833f20c0f8fffc03cc4f0fc000c030fc3cff000f1
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcf0fffc0fc30fffc3fcf3ff
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 2) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 2) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 25083365497
noncomputable def c976t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff03f83f230f8ffc00c0cfc03c43f3
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c976t⟩
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  decide +kernel
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 25211365497
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f8c3e03f80f100c0cfc3ff03f2
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3ff83f3f0ffcff
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 25403365497
noncomputable def c978tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfe0fc43f230f8ffc00c03f033f00f1
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f0ff8ffe0fcccff
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c978t⟩
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  decide +kernel
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 25467365497
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe0fc8c3e03f80f100c0cfc3ff03f1
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff3ff83f3f0ffcff
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 187437557
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0c0ccfe30f80fe0ff83f10f34ffc00c0cfc03c43f2
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 827437557
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8ff10f340f100c0cfc3ff0cf1
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefffbcfef0f80fe33f83fe
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 2619397597
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccd30cb0f103370cdf3f003100c3c3033f00f1
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f00f0f3f3cf03fb0fecfc8ff230f800f
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 1) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 2619477597
noncomputable def c983tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4c3203f70fd33f703103c4cfc00c3c30f3f30f1
noncomputable def c983tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcff03c3cfcf3c0fec3fbff2cfc8ff230f8c0f
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c983t⟩
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  decide +kernel
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 9019373597
noncomputable def c984tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf10fc4ffcfff0331f0f0cfc00c00f00fc3cfc
noncomputable def c984tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3fe3ff8ccf30f80fe33c83f23fc8cfe
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c984t⟩
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  decide +kernel
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 9019413597
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffc0cc4cfc00c3c3cfcf3cfc
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf03f8ccf0f3cc3e33c83f23fc8f3e
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 781) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 781) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 9019493597
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc433dfff033103c4cfcf3f3c3c00c00f0fcf0ffc
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3c3fe3ff8ccf3cf80fe0fc8ff230f8cfe
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 11707365597
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3030f3c3fe03f8cfe3ff83f10fc8ffc00c0cfc03c4c3e
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 11771365597
noncomputable def c988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c3cf30f80fe0c0c0f103c8cfc00c0c3c3ff03f2
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c988t⟩
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  decide +kernel
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 12347365597
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8ff10fc80f100c0cfc3ff0cf1
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fffe0ccc3fe03f8cfef3f8ffe
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 1) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 15419397597
noncomputable def c990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c320fcb0f13337ccdf3f0c3100c3c3033f00f1
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfff03fb0fe3fcbff230fb03f
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c990t⟩
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tl.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 15419437597
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f23fc4ccd3f340f100c0cfc3ff0cf1
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ffbffe0cffcfef0f80fe33f83fe
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 15419477597
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3f0ffcc3ef0c83f203f80f133f4cfc00c3c30f0c7cfd
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 18363365597
noncomputable def c993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33ffcfff0ffc0330fc0ff30f80f10fcbc3c00c0c3c33f00fe
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c993t⟩
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  decide +kernel
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 19003365597
noncomputable def c994t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3ffc3f33fc3ff03f83f230fbcfc00c0cfc03c7c33
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c994t⟩
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  decide +kernel
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 24827365597
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ffc0cc7cfc00c3c3c33f0ffc
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ffccff0ffc0fe0fc8ff230f83c3
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 123533297
noncomputable def c996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f800330f8ff2ffc80fe0fc8ccdf3340f100c300cc3c73f2
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c996t⟩
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  decide +kernel
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 187533297
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf337c3100c300c00c40f1
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fec3fbff20fcb3f23fc8c3e
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 251533297
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c4ccdf337c3100c300c30c40f1
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fec3fbff20fcb3f23fc8c3e
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 315533297
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f800330f8ff2ffc80fe0fc8ccdf3340f100c300cc3c73f2
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 507533297
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccd03c70f1333703100c300c00c7c31
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f80fec3f8ff2f0c83f2cfcbff2
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 571533297
noncomputable def c1001tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c4ccdf337c3100c300c30c40f1
noncomputable def c1001tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330f80fec3f8ff2f0c83f2cfcbff2
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1001t⟩
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  decide +kernel
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 763533297
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdc3c40cdc33700c00c0c3000300f1
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fbff20fcb3f23fc8c3e
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 827533297
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370f13337c3100c300c30c40f1
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fbff20fcb3f23fc8c3e
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 891533297
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf3340f100c300cf0c70f1
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc0fec3fbff20fcb3f23fc8c3e
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 955533297
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cc03330cc0feffc8c3ec3fb3f2f3343f2c3c4030c0300f13334ff2
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 1147533297
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f803330f8ff2ffc80fe0fc8ccdf3340f100c300cc3c73f2
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 315533397
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfcbccd0fcb0f100c300c03c4ccd
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00f003300f0feffc8c3e03f8003
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 443533397
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cc3e03f800303c4ccd00c000cc0303f2
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 955533397
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3330f80fe30ccccd00c300c03c43f2
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 1083533397
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33373cc03c43f1cc300cc00c00f0c0330cc
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cccffe30cc33303f8cfe0fc8c3e3cf83fe
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 187533497
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4ccdf337c3100c303cc0c40f1
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0fec3fbff20fcb3f23fc8c3e
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 251533497
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c4ccdf337c3100c303c30c40f1
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c0fec3fbff20fcb3f23fc8c3e
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 315533497
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c003c00c0feffc8c3ec3fb3f2f3343f2c3c4030c0f00f13334ff2
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 443533497
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0303fb0feffcb3f23fc8c3ef3370f1333703c00c003c03c43f2
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 507533497
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x300c0fec3fbff2cfc8ff230fbccdc034ccdc3c4030c0f00f100343f2
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 763533497
noncomputable def c1016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc3303fb0feffcb3f23fc8c3ef3370f1333703c00c3c3003c43f2
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1016t⟩
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  decide +kernel
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 827533497
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0fec3fbff2cfc8ff230fbc323337ccd03c4030c0f3c31c3c43f2
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 891533497
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc0fec3fbff2cfc8ff230fbc323337ccd03c4030c0f3c31c3c43f2
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 955533497
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c33c3f8c3330f8ff2ffc80fe0fc8ccdf3340f100c303cc3c73f2
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 1147533497
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33340cdc3340f100c003cc0f30f1
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0fec3fbff20fcb3f23fc8c3e
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 1211533497
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f8c3330f8ff2ffc80fe0fc8ccdf3340f100c303cc3c73f2
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 443533597
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3330cf3e0fc8c3e03fb33c03c703c00c03300cf0ccd
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 1083533597
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdcff00f10fc70fc00c03f0c0f03fc
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff33ff8cf30fcccfe0fc8c3e03f83fe
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 1339557217
noncomputable def c1024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fec03cc3e3fcbff203fbccd0fcb0f100c00f133373f2
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1024t⟩
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  decide +kernel
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 2619557217
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8ccdf3340f100c0031f0c70f1
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0fec3fbff20fcb3f23fc8c3e
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 3899557217
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccdf3340f100c0c31f0c70f1
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c0fec3fbff20fcb3f23fc8c3e
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 5243557217
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf00f03fbff230fb0fecfcbccd0fcb0f100c00f13334ff2
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 5883557217
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c334ccdf3370f100c0c3003c40cd
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc03c033003c0fe3fcbff230fb0fe
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 7739557217
noncomputable def c1029t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cc3e03f800f0334ccd00c0c3003c43f2
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  decide +kernel
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 9019557217
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c3f230f80fe03c4ccd00c0c31f0c7c32
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 10299557217
noncomputable def c1031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03c3f230f80fe3334c3200c3c3103c7c32
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1031t⟩
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  decide +kernel
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 11643557217
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f230f8ff13334fcdcfc00f100c3030c3c0cf1
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30cfcf3cc033c0f00f0ff8ffe03f8cfef3fbffe
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 12283557217
noncomputable def c1033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f30f80fe30ccccd00c3c3003c43f2
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1033t⟩
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  decide +kernel
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 14139557217
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3370cd33370f100c0c3003c40cd
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0fe00fcc3ecfc8ff2ffc80fe
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 15419557217
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc0fec3fbff2cfc8ff230fbc323337ccd03c403030c7c31c3c43f2
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 16699557217
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc0fec3fbff2cfc8ff230fbc32f334c32c3c4030f0c40f133343f2
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 18043557217
noncomputable def c1037tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf337cf133370f100c303003c4cf1
noncomputable def c1037tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f8c3ef0f8ff2ff343f2cfcbff2
noncomputable def c1037tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c1037tll c1037tlr
noncomputable def c1037trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fffe300f3fe33fbcfe0ff8ffe
noncomputable def c1037trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3ffccff30ffc3fc3ffcff
noncomputable def c1037tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12351) c1037trl c1037trr
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1037t⟩
theorem c1037tll_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tll.values = true := by
  decide +kernel
theorem c1037tlr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tlr.values = true := by
  decide +kernel
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c1037tll c1037tlr (by decide +kernel) c1037tll_closed c1037tlr_closed
theorem c1037trl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037trl.values = true := by
  decide +kernel
theorem c1037trr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037trr.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12351) c1037trl c1037trr (by decide +kernel) c1037trl_closed c1037trr_closed
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 18683557217
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x303fc3f8c3330f8ff2ffc80fe0fc8ccdf3340f100c3c30c3c73f2
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 20539557217
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc8ccd0f34fcd3fc00f100c0cf00fc03f1
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0ffcffe03f8cfe0ffb03f
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 21819557217
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3e3f343f230f8ff100c00f133c4ccd
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcffe33fbcfe0ffbffe
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 23163557217
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cbccd33cbc0d00c00f1c3c4ccd
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ff0fec00cc3ecfc8ff2ffc80fe
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 23803557217
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c334ccdf334c0df0340f100c0c30c3c40cd
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0fc0fec3fb0333fcbff2f3c83f2cfc8c3e
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 123573297
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc3e03f800303c4ccd00c000c0c303f2
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 763573297
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf130337330c00c30330c003c733300c0300330000c330300ccc3300c
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcf3333cc00f3033f8c033303cc303e0ccf83ccd03334cccd00fc800fe
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 2) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 251573397
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3200fc83fcd0c33433cd00cc830f10cfc40f0c000c0030c003c43ff1
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff80c033cff80ffe0fff8f0fe00ff800fe0c0f8f03e0c3f833fe
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 2 3 2 0xc0), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 2) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 571573397
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x16f382000157d4e08fb6beaf8d9000efabed54fb6800b8d900016920e08003aed2da1000efb4b68400055f691c00000000600000017691c0000000ca04003800bb3d
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2ed24030000fb4900c07dd5f66ca3edafae5f1807d81766ca000f97d5fb807dd72fab6db6397d72fb6d88000cae0000002de580003eafa9e01f60cbead8fb680197c6
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671090062) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7d720066afb0176cbeafb49769572f065efabc0058000), (unpackWindows 4 3 5 0x1f67db40038000), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 2) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671090062) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 891573397
noncomputable def c1047tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f3200fc83fcd0c33433cd0ccc8f0f13cfc40f0c000c0030c003c4fff1
noncomputable def c1047tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fffe030cc3ffefcff80ffe3fffbf0fe0cff800fe0c0fbf03e3c3f8f3fe
noncomputable def c1047t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c1047tl c1047tr
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1047t⟩
theorem c1047tl_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tl.values = true := by
  decide +kernel
theorem c1047tr_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047tr.values = true := by
  decide +kernel
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 2) c1047t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c1047tl c1047tr (by decide +kernel) c1047tl_closed c1047tr_closed
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 763573497
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf3f0cccf330fbccd0fc80fe03c4f3cfcf3c3c00c3c300cf0ccd
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 571573597
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f8fcd0cc83f233c4ff100c033c03c4ccd
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30ff8ffefff8cfe3cfbf3e03fbcfe
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 9019597217
noncomputable def c1050tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f203fc833320cf343fcd0fcc8f3f13ffc400f1000c00c313c3c430cd
noncomputable def c1050tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f03c3cfffe03ff83ffeffff833fe3cff8f0fefc0f800fefc3fbf3fe
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c1050t⟩
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tl.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tr.values = true := by
  decide +kernel
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 123613297
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3fb00330f8ff2ffc80fe0fc8cfdf3f40f100c3c0cc3c73f2
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 187613297
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f7c3100c3c0c00c40f1
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3fbff20fcb3f23fc8c3e
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 251613297
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32c3c4cfdf3f7c3100c3c0c30c40f1
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00c0fec3fbff20fcb3f23fc8c3e
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 315613297
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3003c3f800330f8ff2ffc80fe0fc8cfdf3f40f100c3c0cc3c73f2
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 443613297
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfec00c3f233f7cfd30fbc0c03c7c3000c0c3030300fd
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 507613297
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec00fc320fc8c3ef0c40f100c3c0c30c4cfd
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 571613297
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfec00fc320fc8c3e03c4cfd00c3c0cf0c4c32
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 763613297
noncomputable def c1058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc3c40fdc3f7c0c00c0c3030300f1
noncomputable def c1058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3fbff20fcb3f23fc8c3e
noncomputable def c1058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1058tl c1058tr
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1058t⟩
theorem c1058tl_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tl.values = true := by
  decide +kernel
theorem c1058tr_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058tr.values = true := by
  decide +kernel
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1058tl c1058tr (by decide +kernel) c1058tl_closed c1058tr_closed
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 827613297
noncomputable def c1059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7c3100c3c0c30c40f1
noncomputable def c1059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3fbff20fcb3f23fc8c3e
noncomputable def c1059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1059tl c1059tr
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1059t⟩
theorem c1059tl_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tl.values = true := by
  decide +kernel
theorem c1059tr_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059tr.values = true := by
  decide +kernel
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1059tl c1059tr (by decide +kernel) c1059tl_closed c1059tr_closed
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 891613297
noncomputable def c1060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f40f100c3c0cf0c70f1
noncomputable def c1060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc0fec3fbff20fcb3f23fc8c3e
noncomputable def c1060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1060tl c1060tr
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1060t⟩
theorem c1060tl_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tl.values = true := by
  decide +kernel
theorem c1060tr_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060tr.values = true := by
  decide +kernel
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1060tl c1060tr (by decide +kernel) c1060tl_closed c1060tr_closed
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 955613297
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cf03330cc0feffc8c3ec3fb3f2f3f43f2c3c4030f0300f133f4ff2
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 1211613297
noncomputable def c1062t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfec0cc3f233cbcf230fbc3d33f7c0c00c3c3003c7cfd
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1062t⟩
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  decide +kernel
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 187613497
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f7c3100c3c3cc0c40f1
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fec3fbff20fcb3f23fc8c3e
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 251613497
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3032c3c4cfdf3f7c3100c3c3c30c40f1
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c0fec3fbff20fcb3f23fc8c3e
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 315613497
noncomputable def c1065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00c003c00c0feffc8c3ec3fb3f2f3f43f2c3c4030f0f00f133f4ff2
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1065t⟩
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 1) c1065t.values = true := by
  decide +kernel
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 443613497
noncomputable def c1066t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030fc8c3e03f80f100c0c3cf0f0cfd
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1066t⟩
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 1) c1066t.values = true := by
  decide +kernel
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 507613497
noncomputable def c1067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fbc03f3f43f230f8c3df0f7c3c00c3c3003c4cfd
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1067t⟩
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  decide +kernel
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 763613497
noncomputable def c1068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3f230f80fe03c4cfd00c3c30f0f3cfd
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1068t⟩
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  decide +kernel
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 827613497
noncomputable def c1069t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3f230f80fe03c4cfd00c3c3cf0c7c32
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1069t⟩
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  decide +kernel
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 891613497
noncomputable def c1070t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3f230f80fe03c4cfd00c3c3cf0c7c32
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1070t⟩
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  decide +kernel
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 955613497
noncomputable def c1071t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3e03f8cfd00c3c3c03c43f2
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1071t⟩
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 1) c1071t.values = true := by
  decide +kernel
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 1147613497
noncomputable def c1072t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330fc8c3e03f8cfd00c3c3c03c7cfd
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1072t⟩
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  decide +kernel
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 1339637237
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff7cfd3ff7cf1c3c4cf133f73ccc3303ccc030030c0c000c03300f1
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33cffe0ffb3fefff8cfe03fb0fe30fb3f23fcbff2f0fbcfe
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 1339637297
noncomputable def c1074tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b658009ab5dd6c00264d00000003281000e0026ad575b000018000000000602d2b00001803d6c0000600f5b0009934
noncomputable def c1074tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2d2c800048e000004b4e0800035f1382000a000123807a8003cd93d7696beb1775da5afac5ada4000f366cba8003cd9
noncomputable def c1074tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 979040965) c1074tll c1074tlr
noncomputable def c1074trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2b65812d7d63d6c04b572b75b012d5ca000e04b5f58f5b25af8ae5d7200012380000009696000096be27b75b25af8ae
noncomputable def c1074trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2bba812db3f01ea0002c9ecba8000b2701ea04b6cfecba80096e6aeead7c776ab6900096e601ea0025b9ab690000b27
noncomputable def c1074tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32939908570) c1074trl c1074trr
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055622431886) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x4b5e04b40048000), (unpackWindows 11 3 5 0x1baecf5deeb63d6d5dd6cba80f5ada55b2c0038000), c1074t⟩
theorem c1074tll_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tll.values = true := by
  decide +kernel
theorem c1074tlr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tlr.values = true := by
  decide +kernel
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 979040965) c1074tll c1074tlr (by decide +kernel) c1074tll_closed c1074tlr_closed
theorem c1074trl_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074trl.values = true := by
  decide +kernel
theorem c1074trr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074trr.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32939908570) c1074trl c1074trr (by decide +kernel) c1074trl_closed c1074trr_closed
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 2) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055622431886) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 1339637337
noncomputable def c1075tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f03cc3f30c3c3c3000c303030c3330
noncomputable def c1075tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdf3c4ff1ffc40f1cc330cccf30cf1
noncomputable def c1075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12300) c1075tll c1075tlr
noncomputable def c1075trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe3cfbf3e03f8c3ef3f4ffd0fcbc3e
noncomputable def c1075trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33cc0f0ff8ffefffbc0f
noncomputable def c1075tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c1075trl c1075trr
noncomputable def c1075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1075tl c1075tr
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1075t⟩
theorem c1075tll_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tll.values = true := by
  decide +kernel
theorem c1075tlr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tlr.values = true := by
  decide +kernel
theorem c1075tl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12300) c1075tll c1075tlr (by decide +kernel) c1075tll_closed c1075tlr_closed
theorem c1075trl_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075trl.values = true := by
  decide +kernel
theorem c1075trr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075trr.values = true := by
  decide +kernel
theorem c1075tr_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c1075trl c1075trr (by decide +kernel) c1075trl_closed c1075trr_closed
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1075tl c1075tr (by decide +kernel) c1075tl_closed c1075tr_closed
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 1339637377
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cbc3233f7cf1ffc4ffd03c73ccf0c700c00c3030c330cf1
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fffe0ff8ffef03c0fe33f8c3efcc83f2f0fbcfe
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 1339637437
noncomputable def c1077tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f3c3cc3f0cfcf0c303c00c303030c0c3c
noncomputable def c1077tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf3c40fdc3f70f13ff3ffc03c4cf1
noncomputable def c1077tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c1077tll c1077tlr
noncomputable def c1077trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f8c3ef0f80fecfc8ff23ff7ffd0fcbff2
noncomputable def c1077trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf303fc0ff33cffef3f83fecffbffe
noncomputable def c1077tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c1077trl c1077trr
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1077t⟩
theorem c1077tll_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tll.values = true := by
  decide +kernel
theorem c1077tlr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tlr.values = true := by
  decide +kernel
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c1077tll c1077tlr (by decide +kernel) c1077tll_closed c1077tlr_closed
theorem c1077trl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077trl.values = true := by
  decide +kernel
theorem c1077trr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077trr.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c1077trl c1077trr (by decide +kernel) c1077trl_closed c1077trr_closed
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 1339637477
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cbffd30cbcfdf3c4cfd3ff70f1f0c40f1c3f0030c0c303ccff0cf1
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fc0ff33cffe0ffb3fefff8cfe03fb0fe30fb3f23fcbff2f0fbcfe
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 1339637537
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd33f43fd33c73fc03c7cf1c0f0ff0ffc0cf000c3030f3c30fc
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fffef03fccf0ff8cfef3fbc3e0fc8c3e03f8ffe
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 1339637557
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f4ffdf3c4ff1ffc73fc03c703c00c3030c3f0cf1
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3cffefffbc0f33fbcfe30fbc3e03f83fe
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 1339637577
noncomputable def c1081tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xdaecf8be7136bb25af9c43d6c96be7136bb00099b4000000006036bb00001803d6c0000600f5b00099b4
noncomputable def c1081tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d7696bd734f5d80095cddaf696bd734003be2fac50000000ca040038009ab5000e96beb176bd80095cd
noncomputable def c1081tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1055284984260) c1081tlll c1081tllr
noncomputable def c1081tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa000123800035f1382000117c4e0807a8003cd93d76f8bd7357b58003cd9aed6000f364000012d382
noncomputable def c1081tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3d76d7c5eb8f5d812d7aedaf6d7c5eb80003e2f89e3d7200012380000009696000096be27b6bd812d7ae
noncomputable def c1081tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3761451828366) c1081tlrl c1081tlrr
noncomputable def c1081tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3761785468365) c1081tll c1081tlr
noncomputable def c1081trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5ed6d7cf76abb58133dda01ea04cf768003c5f17d63d7717c5eb8003812d7d6000ed7c5f597b58133dda
noncomputable def c1081trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5ed696be3babb580096e601ea0025b9807ac5f3dda01ead7cf7697b5c5f3ddaaed717cf7697b580096e6
noncomputable def c1081trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3003715108314) c1081trll c1081trlr
noncomputable def c1081trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1eb17c6cfd7b5c5f1b3faed717c6cfebb5b5f1b3f01ea04b6cfd7b5b5f1b3f01ead7c6cfd7b5812db3faed60002c9c07a8000b2701eaf8be3b807aa5af8ee5ed6f8be3babb5be2f8ee5ed60002c9ebb5812db3f
noncomputable def c1081tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3003698051310) c1081trl c1081trr
noncomputable def c1081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3761793603502) c1081tl c1081tr
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x117c5af8be2f4b5e04b40048000), (unpackWindows 7 3 5 0x7aef6bd80f5aed6bdac0038000), c1081t⟩
theorem c1081tlll_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tlll.values = true := by
  decide +kernel
theorem c1081tllr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tllr.values = true := by
  decide +kernel
theorem c1081tll_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1055284984260) c1081tlll c1081tllr (by decide +kernel) c1081tlll_closed c1081tllr_closed
theorem c1081tlrl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tlrl.values = true := by
  decide +kernel
theorem c1081tlrr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tlrr.values = true := by
  decide +kernel
theorem c1081tlr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3761451828366) c1081tlrl c1081tlrr (by decide +kernel) c1081tlrl_closed c1081tlrr_closed
theorem c1081tl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3761785468365) c1081tll c1081tlr (by decide +kernel) c1081tll_closed c1081tlr_closed
theorem c1081trll_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trll.values = true := by
  decide +kernel
theorem c1081trlr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trlr.values = true := by
  decide +kernel
theorem c1081trl_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3003715108314) c1081trll c1081trlr (by decide +kernel) c1081trll_closed c1081trlr_closed
theorem c1081trr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081trr.values = true := by
  decide +kernel
theorem c1081tr_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3003698051310) c1081trl c1081trr (by decide +kernel) c1081trl_closed c1081trr_closed
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3761793603502) c1081tl c1081tr (by decide +kernel) c1081tl_closed c1081tr_closed
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 2619637217
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f40f100c3031f0c70f1
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c0fec3fbff20fcb3f23fc8c3e
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 3899637217
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c8cfdf3f40f100c0c31f0c70f1
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c0fec3fbff20fcb3f23fc8c3e
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 5243637217
noncomputable def c1084t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00fc0f03fbff230fb0fecfcbcfd0fcb0f100c00f133f4ff2
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1084t⟩
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  decide +kernel
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 5563637217
noncomputable def c1085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03c0fe0fc8c3ec00c0fd33f7c3000c0c3003c7cfd
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1085t⟩
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 1) c1085t.values = true := by
  decide +kernel
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 5883637217
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c3f4cfdf3f70f100c0c3003c40fd
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03f033303c0fe3fcbff230fb0fe
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 6203637217
noncomputable def c1087tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc70f10fc73f133c3cf000c00f0c3c00f1
noncomputable def c1087tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc83f2cfc8ff2cff4ffd33f7cfd0ff7ffd
noncomputable def c1087tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c1087tll c1087tlr
noncomputable def c1087trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ccffefff8033f3f83fe03fb0fe33fb3fe
noncomputable def c1087trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcfc33cccfc03fc0f033fccf
noncomputable def c1087tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c1087trl c1087trr
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1087t⟩
theorem c1087tll_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tll.values = true := by
  decide +kernel
theorem c1087tlr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tlr.values = true := by
  decide +kernel
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c1087tll c1087tlr (by decide +kernel) c1087tll_closed c1087tlr_closed
theorem c1087trl_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087trl.values = true := by
  decide +kernel
theorem c1087trr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087trr.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c1087trl c1087trr (by decide +kernel) c1087trl_closed c1087trr_closed
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 1) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 7739637237
noncomputable def c1088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfd3ff40f133c4ff1cfc0c0c00c3030c3c0f0c
noncomputable def c1088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3cffefffbc0f33fbcfe30fbc3e03f83fe
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1088t⟩
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tl.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088tr.values = true := by
  decide +kernel
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 1) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 7739637257
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f703100c0c0cf033c31
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30f80fec3f8ff2f0c83f2cfcbff2
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 7739637277
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c0c0cf033c31
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30f80fec3f8ff2f0c83f2cfcbff2
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 7739637337
noncomputable def c1091t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0fc8c3e03f80f100c000c3030cfd
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1091t⟩
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  decide +kernel
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 7739637397
noncomputable def c1092t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30f80fe003ccfd00c0c0c03c43f2
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1092t⟩
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  decide +kernel
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 7739637437
noncomputable def c1093t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0fc8c3e03f80f100c3c3030f0cfd
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1093t⟩
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  decide +kernel
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
noncomputable def c1094M : Machine 4 := unpackMachine4 7739637457
noncomputable def c1094t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfef03fc320fc8c3ef0c40f100c0c3cf0f0cfd
noncomputable def c1094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1094t⟩
theorem c1094t_closed : every (GhostNGram.checkLocal c1094M c1094S 1) c1094t.values = true := by
  decide +kernel
noncomputable def c1094 : VerifiedNonhalting4 := ⟨c1094M,
  GhostNGram.check_neverHalts c1094M c1094S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1094t_closed)⟩
noncomputable def c1095M : Machine 4 := unpackMachine4 7739637477
noncomputable def c1095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfef03fc320fc8c3ef0c40f100c0c3cf0f0cfd
noncomputable def c1095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1095t⟩
theorem c1095t_closed : every (GhostNGram.checkLocal c1095M c1095S 1) c1095t.values = true := by
  decide +kernel
noncomputable def c1095 : VerifiedNonhalting4 := ⟨c1095M,
  GhostNGram.check_neverHalts c1095M c1095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1095t_closed)⟩
noncomputable def c1096M : Machine 4 := unpackMachine4 7739637537
noncomputable def c1096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc83f133f4ffd3cf00fc00c03f030f00f1
noncomputable def c1096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33c3fe3cf80fe33f8ffe
noncomputable def c1096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c1096tl c1096tr
noncomputable def c1096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1096t⟩
theorem c1096tl_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tl.values = true := by
  decide +kernel
theorem c1096tr_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096tr.values = true := by
  decide +kernel
theorem c1096t_closed : every (GhostNGram.checkLocal c1096M c1096S 1) c1096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c1096tl c1096tr (by decide +kernel) c1096tl_closed c1096tr_closed
noncomputable def c1096 : VerifiedNonhalting4 := ⟨c1096M,
  GhostNGram.check_neverHalts c1096M c1096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1096t_closed)⟩
noncomputable def c1097M : Machine 4 := unpackMachine4 7739637557
noncomputable def c1097t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03c3f230f80fe03c40fd00c003c30f0cfd
noncomputable def c1097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1097t⟩
theorem c1097t_closed : every (GhostNGram.checkLocal c1097M c1097S 1) c1097t.values = true := by
  decide +kernel
noncomputable def c1097 : VerifiedNonhalting4 := ⟨c1097M,
  GhostNGram.check_neverHalts c1097M c1097S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1097t_closed)⟩
noncomputable def c1098M : Machine 4 := unpackMachine4 7739637577
noncomputable def c1098t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03cc3e03f8cfd00c0c3c03c43f2
noncomputable def c1098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1098t⟩
theorem c1098t_closed : every (GhostNGram.checkLocal c1098M c1098S 1) c1098t.values = true := by
  decide +kernel
noncomputable def c1098 : VerifiedNonhalting4 := ⟨c1098M,
  GhostNGram.check_neverHalts c1098M c1098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1098t_closed)⟩
noncomputable def c1099M : Machine 4 := unpackMachine4 7739637597
noncomputable def c1099t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc3c0cf3cf80fef03ccfd0fc8c3c00c033003c4c3e
noncomputable def c1099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1099t⟩
theorem c1099t_closed : every (GhostNGram.checkLocal c1099M c1099S 1) c1099t.values = true := by
  decide +kernel
noncomputable def c1099 : VerifiedNonhalting4 := ⟨c1099M,
  GhostNGram.check_neverHalts c1099M c1099S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1099t_closed)⟩
noncomputable def c1100M : Machine 4 := unpackMachine4 9723637217
noncomputable def c1100t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0f0fc8c3e03fbc3d33f40f100c3c3030f7cfd
noncomputable def c1100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1100t⟩
theorem c1100t_closed : every (GhostNGram.checkLocal c1100M c1100S 1) c1100t.values = true := by
  decide +kernel
noncomputable def c1100 : VerifiedNonhalting4 := ⟨c1100M,
  GhostNGram.check_neverHalts c1100M c1100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1100t_closed)⟩
noncomputable def c1101M : Machine 4 := unpackMachine4 10299637217
noncomputable def c1101t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c0f30f80fe33f403003c43f2
noncomputable def c1101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1101t⟩
theorem c1101t_closed : every (GhostNGram.checkLocal c1101M c1101S 1) c1101t.values = true := by
  decide +kernel
noncomputable def c1101 : VerifiedNonhalting4 := ⟨c1101M,
  GhostNGram.check_neverHalts c1101M c1101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1101t_closed)⟩
noncomputable def c1102M : Machine 4 := unpackMachine4 11643637217
noncomputable def c1102t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03c003003cc0f0fc8c3e00c00f133f40fe
noncomputable def c1102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1102t⟩
theorem c1102t_closed : every (GhostNGram.checkLocal c1102M c1102S 1) c1102t.values = true := by
  decide +kernel
noncomputable def c1102 : VerifiedNonhalting4 := ⟨c1102M,
  GhostNGram.check_neverHalts c1102M c1102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1102t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part181
