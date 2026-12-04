import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c941M : Machine 4 := unpackMachine4 2946351597
noncomputable def c941tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c803dc0f40f100c0c3cf0f30f1
noncomputable def c941tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f0cf333fc03cfc8ff2ffc80cf
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c941t⟩
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tl.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 1) c941tr.values = true := by
  decide +kernel
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 3010351217
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff00cccf3fc83f2cfcbff230c8c3df0f70f100c00f1c0f7c32
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 3109551217
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f70f100c3c3003c703d
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333cc3ecfc8ff2ffcbc3e
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 3138351217
noncomputable def c944tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c8c3233cb0f100c303103c703d
noncomputable def c944tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fc03cfc8ff2ffc8c0f
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c944t⟩
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tl.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 1) c944tr.values = true := by
  decide +kernel
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 3272751217
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8cfdf3f4c3203c70f100c3c30c0c703d
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0cfc0f333fff20fcb3f23fcbc0e
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 3275951217
noncomputable def c946tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3233f7cfdc0cb0f100c3c3003c703d
noncomputable def c946tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fc0ecfc8ff2ffc8c33
noncomputable def c946t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c946tl c946tr
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c946t⟩
theorem c946tl_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tl.values = true := by
  decide +kernel
theorem c946tr_closed : every (GhostNGram.checkLocal c946M c946S 1) c946tr.values = true := by
  decide +kernel
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c946tl c946tr (by decide +kernel) c946tl_closed c946tr_closed
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 3279151217
noncomputable def c947tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40fdc3f4cfd03c70f100c0c30f0c303d
noncomputable def c947tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f033f0ccccfffc8c0e0fcb3f23fcbc0e
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c947t⟩
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tl.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 1) c947tr.values = true := by
  decide +kernel
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 3288751217
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd30f7c3d33f70f100c3c3003c703d
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff03bc33333cff2f0c83f2cfcbff2
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 3291951217
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cbcfd00cb032c3c703d00c3c3003c4cfd
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc0e30cfc33003b00ecfc8ff2ffc8c0e
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 1) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 3295151217
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8cfdf3f4c3203c70f100c3c30c0c703d
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccfffcbc0e0fcb3f23fcbc33
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 3301551217
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333fff2cfc8ff2f0f8c3233f7cfdc3c4030f0c00f1c0f43f2
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 3304751217
noncomputable def c952tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cbc3d33f7cfd03c70f100c3c30f0c703d
noncomputable def c952tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fcfef0ccccfffcbc3e0fcb3f23fc8cfe
noncomputable def c952t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c952tl c952tr
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c952t⟩
theorem c952tl_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tl.values = true := by
  decide +kernel
theorem c952tr_closed : every (GhostNGram.checkLocal c952M c952S 1) c952tr.values = true := by
  decide +kernel
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c952tl c952tr (by decide +kernel) c952tl_closed c952tr_closed
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 3307951217
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c8cfdf3f70f100c3c3003c703d
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fff20fcb3f23fcbc3e
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 3311151217
noncomputable def c954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333fff2cfc8ff2f0f8c3233f7cfdc3c4030f0c00f1c0f43f2
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c954t⟩
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  decide +kernel
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 3320751217
noncomputable def c955t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333fff2cfc8ff2f0f8c3233f7cfdc3c4030f0c00f1c0f43f2
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c955t⟩
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  decide +kernel
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 3323951217
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fcbff20fcb3fd30cb3f233f703dc3f40f100c3c30c3c7cfd
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fffef0cfccfcffbcfe0ffb0fef0f80fe33f8ffe
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 3327151217
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333fff2cfc8ff2f0f8c3233f7cfdc3c4030f0c00f1c0f43f2
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 3394351217
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff2cfc8ff2f0ccc32f0cb0f100c00f1c0f43f2
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 3458351217
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3fcbff2f0ccc320fcb0f100c00f1c0f73f2
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 3586351237
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff0ccccf3fc83f2cfcbff2c0f40f1c3c4ccc00c300cf330c32
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 3586351257
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fcbc3330cb0f1c0f7ccc00c0ccc03c43f2
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 3586351297
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb0f1c0f4c3200c703100c0cccf3300f1
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33f00f303fc0f3fcbff2f3c83f2cfcbc33
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 1) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 3586351357
noncomputable def c963tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf3dfcf703d0cf733dc0c40f100c0cccf3330f1
noncomputable def c963tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc33f03cccfcfc8ff233cbcf20fcbff2
noncomputable def c963t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c963tl c963tr
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c963t⟩
theorem c963tl_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tl.values = true := by
  decide +kernel
theorem c963tr_closed : every (GhostNGram.checkLocal c963M c963S 1) c963tr.values = true := by
  decide +kernel
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c963tl c963tr (by decide +kernel) c963tl_closed c963tr_closed
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 3586351397
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2c0f4c320fc80f100c0cccf3330f1
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33ff0f333f30fffcbc330c3cf0f
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 3586351457
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333cff20fcb3f2ffc8c32c0f7c3d03c403033f3cfcc3c7c32
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 3586351497
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c3c703d30cb03100c0cfcf3f00f1
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fff20fcb3f23fcbc33
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 3685551217
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc33333fff2cfc8ff2f0f8c3233f7cfdc3c4030f0c00f1c0f43f2
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 3778351217
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3fcbff2f0ccc320fcb0f100c00f1c0f73f2
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 2632759217
noncomputable def c969tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2c0f40fdc3f70f133c703100c303003c7cf1
noncomputable def c969tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf300cc0ff03f3ce3f3bff2cfc8ff20f3bfce
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c969t⟩
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  decide +kernel
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 2635959217
noncomputable def c970tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcb03d00c83f2c3c4cf100c303003c7cf1
noncomputable def c970tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33ffce300cccf0f3b3ce00380cec338fce
noncomputable def c970t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c970tl c970tr
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c970t⟩
theorem c970tl_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tl.values = true := by
  decide +kernel
theorem c970tr_closed : every (GhostNGram.checkLocal c970M c970S 1) c970tr.values = true := by
  decide +kernel
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c970tl c970tr (by decide +kernel) c970tl_closed c970tr_closed
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 2639159217
noncomputable def c971tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc803dc0f43f2c3c4cf100c303003c7cf1
noncomputable def c971tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccf3f3bfceffc83cecf38c03
noncomputable def c971t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c971tl c971tr
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c971t⟩
theorem c971tl_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tl.values = true := by
  decide +kernel
theorem c971tr_closed : every (GhostNGram.checkLocal c971M c971S 1) c971tr.values = true := by
  decide +kernel
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c971tl c971tr (by decide +kernel) c971tl_closed c971tr_closed
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 2645559217
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2bd800037e500000194e08f058003ca101e00001634000665ba9d055801e6f25fd80000281ef600000a040038f32dc0000000006020b4000018083d80000a040000003281
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x15e807985f002a3cc99bfbde800081783fa000205dfde8000817000e000e05fbde8005ec23c16000100e0fe8005ec2ec1e0017ac800a8f37eb27f7a0017b0bb07800060f
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32212752686) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0xf23cc80018000), (unpackWindows 11 3 5 0x1def5fde82bd83fa0056bd800f0ec1e782c0038000), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 2) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 2) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32212752686) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 2655159217
noncomputable def c973tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c703103c70f1c3c03f000c303003c33f0
noncomputable def c973tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb3fd33cbcf2ffc703d0fc73f13fc70fd
noncomputable def c973tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c973tll c973tlr
noncomputable def c973trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f303cf38fce3fcbff20f3bfce
noncomputable def c973trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcfcc3cf0f303fc0f0c3ff0f
noncomputable def c973tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16131) c973trl c973trr
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c973t⟩
theorem c973tll_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tll.values = true := by
  decide +kernel
theorem c973tlr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tlr.values = true := by
  decide +kernel
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c973tll c973tlr (by decide +kernel) c973tll_closed c973tlr_closed
theorem c973trl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973trl.values = true := by
  decide +kernel
theorem c973trr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973trr.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16131) c973trl c973trr (by decide +kernel) c973trl_closed c973trr_closed
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 2664759217
noncomputable def c974tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2c0f4cfdf3f70f133c703100c303003c7cf1
noncomputable def c974tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe300fc0f0ffb3fecfc8ff2ffc8ffe
noncomputable def c974t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c974tl c974tr
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c974t⟩
theorem c974tl_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tl.values = true := by
  decide +kernel
theorem c974tr_closed : every (GhostNGram.checkLocal c974M c974S 1) c974tr.values = true := by
  decide +kernel
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c974tl c974tr (by decide +kernel) c974tl_closed c974tr_closed
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 2667959217
noncomputable def c975tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f23fcb03df0c83f2c3c4cf100c303003c7cf1
noncomputable def c975tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fffe300fc030ffb3fef0f8cfef3f8ffe
noncomputable def c975t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c975tl c975tr
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c975t⟩
theorem c975tl_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tl.values = true := by
  decide +kernel
theorem c975tr_closed : every (GhostNGram.checkLocal c975M c975S 1) c975tr.values = true := by
  decide +kernel
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c975tl c975tr (by decide +kernel) c975tl_closed c975tr_closed
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 2671159217
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f2f3c703d0fcb0f100c303003c4cf1
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc03333cffeffc83fecffbffe
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 2677559217
noncomputable def c977tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c031f00c43ff0000c0c03003fc33ff0
noncomputable def c977tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c80ffd33ff4c0fdcc3c40ff1300f4c3fd
noncomputable def c977tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c977tll c977tlr
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f33cf0ff3f30cffc03c30cf0cf3f300f30ffb300303fc8f0f2fc3c803f200ff8f00f
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c977t⟩
theorem c977tll_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tll.values = true := by
  decide +kernel
theorem c977tlr_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tlr.values = true := by
  decide +kernel
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c977tll c977tlr (by decide +kernel) c977tll_closed c977tlr_closed
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 2) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 2) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 2680759217
noncomputable def c978tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c40f100c3030c0c70f1
noncomputable def c978tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff73fd3ff70fd3fc7ff1c0f43fd
noncomputable def c978tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c978tll c978tlr
noncomputable def c978tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3fc0f300cc0f333cffe0ffb3fe3fcbcf20fcb3f2ffcbffe
noncomputable def c978t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c978tl c978tr
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c978t⟩
theorem c978tll_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tll.values = true := by
  decide +kernel
theorem c978tlr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tlr.values = true := by
  decide +kernel
theorem c978tl_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c978tll c978tlr (by decide +kernel) c978tll_closed c978tlr_closed
theorem c978tr_closed : every (GhostNGram.checkLocal c978M c978S 1) c978tr.values = true := by
  decide +kernel
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c978tl c978tr (by decide +kernel) c978tl_closed c978tr_closed
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 2683959217
noncomputable def c979tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf20fcb3fdc0f70fd33cb0f133c703100c303003c7cf1
noncomputable def c979tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf303fc0ff33cffefff83fe3fcbff2cff8c03
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c979t⟩
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  decide +kernel
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 2754359217
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3fcbff2300f0320fcb0f100c00f1c0f73f2
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 2946359237
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff2cfc8ff2300f0f1c0f700c00c000c03c43f2
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 2946359337
noncomputable def c982tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f400f1300f4c031000c0303030033c031
noncomputable def c982tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cf00ffc03f30033c3cbf0f200fc8300f
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c982t⟩
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tl.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tr.values = true := by
  decide +kernel
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 2) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 2946359397
noncomputable def c983t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c00030c00f3003003c4c03d000c0000c3003003f2
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c983t⟩
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 2) c983t.values = true := by
  decide +kernel
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 2946359537
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf00ff403f2cc00c00f1000c030f0300f0c03d
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 2) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 2946359577
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb03d03cb0f2c0c40f100c003cc0f30f1
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333fff20fcb3f23fc8c03
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 2946359597
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc33d003c40cf1300f4033c000c00330300f0c33c
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33f3cc30c33c0cc3cc00c30c3cc30c3cc3
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 2) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 2) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 3077559217
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33f00effc800e300c3f2cfcb0f100c00f1c0f4ff2
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 3093559217
noncomputable def c988tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c8c03d003f7c031000c03030300c400f1
noncomputable def c988tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc33cf00ffc03f3003fc3c803f230038300f
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c988t⟩
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tl.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tr.values = true := by
  decide +kernel
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 2) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 3125559217
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf00fc8c03ecc00cc03d000c030f0003c403fd
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 2) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 3266359217
noncomputable def c990tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0f4cfdf3f40f100c3c30c0c70f1
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fff20fcb3f23fc8c33
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c990t⟩
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tl.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 3394359217
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc333fcbff2f0cfc320fcb0f100c00f1c0f73f2
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 3586359237
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fc8c33c0f40f1c3c40cc00c000cc3303f2
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 3586359337
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcfd0f3f4c03d303c7c0f1f00f4c0ccf0330f330000c03330fccc000f1
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf3cc3ff30f0c33ff3f2cc0cc33f2ff3f403f23cfc8330f
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 2) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 3586359397
noncomputable def c994tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcccff333cccc0f3333cccf03300ccc000c00cf030330cccc
noncomputable def c994tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1c33c700f1303c7c0f1300c7c031f0f30cfccf3f3000f1
noncomputable def c994tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50124) c994tlll c994tllr
noncomputable def c994tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf3d303f4c33df0cf4cf3d33fc4c03df33c403f130fc7c03d
noncomputable def c994tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0f200fc830f2cc3c8f0f2f0ff4cffd333f7ccfd30ff7cffd
noncomputable def c994tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c994tlrl c994tlrr
noncomputable def c994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c994tll c994tlr
noncomputable def c994trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3330cccc3ff2cffcb30333cfcbf3f2f0fc833f2ccfc80ff2
noncomputable def c994trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff3cc03f30f3cf3cf33f3cfcccff333cccff3330fccfff33
noncomputable def c994trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209715) c994trll c994trlr
noncomputable def c994trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30cfcc33cf30ffcc3f3f0ff0c3c330ffc03c030f30c3f330f
noncomputable def c994trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fcf3ff3f33cf3cf3c3fcf3f33ffccffc33c3ccfcf33c33cf
noncomputable def c994trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61647) c994trrl c994trrr
noncomputable def c994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c994trl c994trr
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 7 3 2 0x3f3f30fc300), c994t⟩
theorem c994tlll_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tlll.values = true := by
  decide +kernel
theorem c994tllr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tllr.values = true := by
  decide +kernel
theorem c994tll_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50124) c994tlll c994tllr (by decide +kernel) c994tlll_closed c994tllr_closed
theorem c994tlrl_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tlrl.values = true := by
  decide +kernel
theorem c994tlrr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tlrr.values = true := by
  decide +kernel
theorem c994tlr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c994tlrl c994tlrr (by decide +kernel) c994tlrl_closed c994tlrr_closed
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c994tll c994tlr (by decide +kernel) c994tll_closed c994tlr_closed
theorem c994trll_closed : every (GhostNGram.checkLocal c994M c994S 2) c994trll.values = true := by
  decide +kernel
theorem c994trlr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994trlr.values = true := by
  decide +kernel
theorem c994trl_closed : every (GhostNGram.checkLocal c994M c994S 2) c994trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209715) c994trll c994trlr (by decide +kernel) c994trll_closed c994trlr_closed
theorem c994trrl_closed : every (GhostNGram.checkLocal c994M c994S 2) c994trrl.values = true := by
  decide +kernel
theorem c994trrr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994trrr.values = true := by
  decide +kernel
theorem c994trr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61647) c994trrl c994trrr (by decide +kernel) c994trrl_closed c994trrr_closed
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c994trl c994trr (by decide +kernel) c994trl_closed c994trr_closed
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 2) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 3586359537
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffd33ff400f1300f4c0fd303f0c031000c033f0ccfc3c031
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cfccf3cf00ffc03c30cf00fcb3033cc3c8f0f2fc3cb300f
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 2) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 3586359577
noncomputable def c996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33fff2cfc8ff230cf0f1c0f70fc00c00fc03c43f2
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c996t⟩
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  decide +kernel
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 3586359597
noncomputable def c997tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4c031f00c40ffc000c00ff0303f0cffc
noncomputable def c997tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cb30f23c3c8cffd300f4c0fd30ff430f2
noncomputable def c997tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c997tll c997tlr
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcff3f33cf0ff3f30cffc03c30cf0cf3f300f0ffcf3ff3ccfcc0ff2cc0cc33f303fccf00f
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c997t⟩
theorem c997tll_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tll.values = true := by
  decide +kernel
theorem c997tlr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tlr.values = true := by
  decide +kernel
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c997tll c997tlr (by decide +kernel) c997tll_closed c997tlr_closed
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 2) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 2) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 3733559217
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcfdff3f40cfd300f7c03d0f3f400f1303c4f330000c03330fccc3c0f1
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf3cc3ff30f0c33fc0cecc0cff3f20cfc8f3f230338330f
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 2) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 3765559217
noncomputable def c999tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffd0c3c8c03d303f40ffd300c7c031000c033f0ccfc000f1
noncomputable def c999tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33cfccf3cf00ffc03c30cf303fb30333c3cbf0f200fcb300f
noncomputable def c999t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c999tl c999tr
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c999t⟩
theorem c999tl_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tl.values = true := by
  decide +kernel
theorem c999tr_closed : every (GhostNGram.checkLocal c999M c999S 2) c999tr.values = true := by
  decide +kernel
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 2) c999t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c999tl c999tr (by decide +kernel) c999tl_closed c999tr_closed
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 2562375217
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3f3fdc3f43fd0fc80f10fc43f000c0cf03fc303d
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 2565583277
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc800e0f38cf100c00cc03c703d
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 2565583297
noncomputable def c1002tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233cb03d33c7cf103cb03103c70cc00c00cc00c70f1
noncomputable def c1002tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0fff3800ff03c3cecf38ff20fcb3f2ffc8fce
noncomputable def c1002t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1002tl c1002tr
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1002t⟩
theorem c1002tl_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tl.values = true := by
  decide +kernel
theorem c1002tr_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002tr.values = true := by
  decide +kernel
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1002tl c1002tr (by decide +kernel) c1002tl_closed c1002tr_closed
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 2565583477
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f230383ce03c4cf100c303003f303d
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 2565583497
noncomputable def c1004tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3c8cf1f3c703dc0c40f100c00fcc3f30f1
noncomputable def c1004tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33ffce303fc0f0f3b3cecfc8ff2ffc8fce
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1004t⟩
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tl.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tr.values = true := by
  decide +kernel
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 2635983217
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300cccf00380ce0f3b03d00c80f100c303033c43f2
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 3275983217
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3fc703dc3f4cf100c3c3003c43f1
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0f38c33333c00ecff40320fc80ce
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 2581583217
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f2c3f73fd0f38ff1c0f40f100c033033c733d
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 2975183217
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3cecff43f20c0f03dccf4cf100c00f13fc70fd
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 3615183217
noncomputable def c1009t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0cccccf0fcb0fdcff43cec0f43f13fc40f100c00f033c733d
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1009t⟩
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  decide +kernel
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 2597583297
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f233cb03d33c7cf103cb03103c7ccc00c0ccc00c70f1
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc0ffffb00ff03c3fecff8ff20fcb3f2ffc8ffe
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 2597583497
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333fffef03c3fef3c83f23ffb03d33c7cf1c0c403033f3cfc03c4cf2
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 2667983217
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x333fffef00c3fe33fbcfe3ff83f2c0f7c3233c4030c0c00f1f3c7c3e
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 3307983217
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfd0ff70fdffc703d33f7cf10fc40f100c3c3033c4ff1
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3fffe0ff8ffef0cfc3e33fbc323ff7ffd0fcbcfe
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 2613583217
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f2c3f73fd0ff83f13fc40f100c03f033c703d
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 3007183217
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0ffb3fd0fc83c3ccf4ff1c0f40f100c033033c70fd
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 3647183217
noncomputable def c1016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0ffb3fd0fc83f3c0f43f13fc40f100c03f033c70fd
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1016t⟩
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  decide +kernel
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 2626399237
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ccc33fcbff2f30f03d0fc80f100c300cc3c73f2
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 2626399297
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf330fff2000fcc3cfcb03d0fc80f100c300cc3c4ff2
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 2626399337
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf0fcb33d03f4cc303c730c033033000c0c30c03303d
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 2626399537
noncomputable def c1020tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c70fc0ff33fc3fc303c00c0cf00fc00fc
noncomputable def c1020tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c33f0cccfcff43f2c0f70fd0ff4cc3
noncomputable def c1020t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1020tl c1020tr
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1020t⟩
theorem c1020tl_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tl.values = true := by
  decide +kernel
theorem c1020tr_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020tr.values = true := by
  decide +kernel
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1020tl c1020tr (by decide +kernel) c1020tl_closed c1020tr_closed
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 2757599217
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ccc3ffcb00ef30c3f2cfcb0f100c00f1c0f4ff2
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 2773599217
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cccf033b00ecc38cc303f703dccf433000c0c3003c43f2
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 2805599217
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff703dc3f43fd3fc00f100c0cf00fc03f1
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3c3c33f0cccf0ffb3fec0f80fec3f8cc3
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 2946399237
noncomputable def c1024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf330f3fd0fc8fc3c0f40f10fc43f000c00f00c330fd
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1024t⟩
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  decide +kernel
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 2946399257
noncomputable def c1025t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8cc303c40300c3303d
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1025t⟩
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  decide +kernel
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 2946399277
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c80f1c3c703d3c33f0c00c030ccc33031
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fcc3303fc0f3fcbff2f3c83f2cfc8cc3
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 2946399297
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f2030ccc303c703d00c03300c3333d
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 2946399337
noncomputable def c1028t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2330f03d00c030c03c733d
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  decide +kernel
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 2946399357
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccf7c3d0cf703dc3c403d30f733100c70313c300300cc030cfc300f1
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf033cccf3c3cc0ff03ff0f330fff2030c3f233cbcf23fcbcc3
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 2946399377
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x330cccf0fc8c033c0f03dccf430c00c000c03c4032
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 2946399397
noncomputable def c1031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc8003330f03d00c030c03c733d
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1031t⟩
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  decide +kernel
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 2946399437
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf40f1c0f4ff000c033033c033c
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cfc3333ccc30ff73fd0fc83c3
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 2946399477
noncomputable def c1033t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03cccf330fcf20fcbcc3c0f703103c4f3c00c033cfcf0cf2
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1033t⟩
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  decide +kernel
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 2946399497
noncomputable def c1034t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8cc303c40300cf303d
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1034t⟩
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  decide +kernel
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 2946399537
noncomputable def c1035t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf330f3fd0fc8fc3ccf43f1c0f433c00c00f003c70fd
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1035t⟩
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  decide +kernel
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 2946399557
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c3f2330f03d00c033c03c733d
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 2946399597
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333c3f2030ccc303c703d00c03300cf333d
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 3010399217
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c8cf23cf433dccf7f3d00f40f1c3c433100c3031ccc703d
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0ff03cf0f033ccc3f30fff20fc8ff2030cc0f
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 3077599217
noncomputable def c1039t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf330c3f20c38fc3c3f43f1c0f43f000c00f003c73fd
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1039t⟩
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  decide +kernel
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 3093599217
noncomputable def c1040t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333c30e330f33d00c00f1c0f43f2
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c1040t⟩
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  decide +kernel
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 3125599217
noncomputable def c1041t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf330c3f20cf8fc3c3f703dccf40f100c00f00fc73fd
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1041t⟩
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  decide +kernel
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 3266399337
noncomputable def c1042t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc0f43f233cfc0c00c000c30300f1
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1042t⟩
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  decide +kernel
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 3266399537
noncomputable def c1043tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf10ff0ffcfff0cfc00c03f0f0f3cfc
noncomputable def c1043tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cff3333c3f2c0f70fdcff4cf3
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1043t⟩
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tl.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tr.values = true := by
  decide +kernel
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 3586399237
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfc0f43f233cc3cc00c000c03300f1
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 3586399257
noncomputable def c1045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f3cff3333ccf3cff43f20fcf0fdc0f40fd03c40300fc03cc0fc43fd
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1045t⟩
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  decide +kernel
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 3586399297
noncomputable def c1046tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff703d03f70fd03c43f100c03f00f3003d
noncomputable def c1046tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf033cccf0f3c3f30fc80f333ccff3
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13309) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1046t⟩
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tl.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tr.values = true := by
  decide +kernel
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13309) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 3586399337
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3ccf3cff43f23fcf03dccf43cc00c033003c70fd
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 3586399357
noncomputable def c1048tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4331ccc40f13f33fcc00c03f00f33031
noncomputable def c1048tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd3cf7f3dc3f433dcfc403dc0f733d
noncomputable def c1048tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1048tll c1048tlr
noncomputable def c1048trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff303cccf3f3ccff233cbcf20fcbff2
noncomputable def c1048trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3ff0f303fc0f3c3c0cf
noncomputable def c1048tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c1048trl c1048trr
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c1048t⟩
theorem c1048tll_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tll.values = true := by
  decide +kernel
theorem c1048tlr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tlr.values = true := by
  decide +kernel
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1048tll c1048tlr (by decide +kernel) c1048tll_closed c1048tlr_closed
theorem c1048trl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048trl.values = true := by
  decide +kernel
theorem c1048trr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048trr.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c1048trl c1048trr (by decide +kernel) c1048trl_closed c1048trr_closed
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 3586399377
noncomputable def c1049t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0fc8cf33fcf0fdcff40f100c03ccc0f4332
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1049t⟩
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  decide +kernel
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 3586399397
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf3fccccf0ccf3fd0fc8cf3ccf43f1c0f43cc00c00f003c70fd
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 3586399437
noncomputable def c1051tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd0fc7ffc03c703d0ff0cfcf3f03f000c3c30f0f0ffc
noncomputable def c1051tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf3fcfff30f3ccf3f3cf3fdf3f43fd0fc83f3
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c1051t⟩
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tl.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051tr.values = true := by
  decide +kernel
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 1) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 3586399457
noncomputable def c1052tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdc0f40fdc3f40f100c03f00ff03f1
noncomputable def c1052tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3fccccf0f3ccf3cff4ffd0fc83f3
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1052t⟩
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  decide +kernel
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 3586399497
noncomputable def c1053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xccf0fc8cf303c40300ff303d
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1053t⟩
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  decide +kernel
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 3586399537
noncomputable def c1054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3ccf3cff43f23fcc3f1c0f43fc00c03f003c70fd
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1054t⟩
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  decide +kernel
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 3586399557
noncomputable def c1055t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0fc8cf33fcf03dc3f40f100c03fc0fc73fd
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1055t⟩
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  decide +kernel
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
noncomputable def c1056M : Machine 4 := unpackMachine4 3586399577
noncomputable def c1056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccf3f3c3f233ccff3c0f70fd00c03fc03c73fd
noncomputable def c1056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1056t⟩
theorem c1056t_closed : every (GhostNGram.checkLocal c1056M c1056S 1) c1056t.values = true := by
  decide +kernel
noncomputable def c1056 : VerifiedNonhalting4 := ⟨c1056M,
  GhostNGram.check_neverHalts c1056M c1056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1056t_closed)⟩
noncomputable def c1057M : Machine 4 := unpackMachine4 3586399597
noncomputable def c1057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333cfcf0fcc3f233ccff3c3f43f1c0f43fc00c03f003c73fd
noncomputable def c1057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1057t⟩
theorem c1057t_closed : every (GhostNGram.checkLocal c1057M c1057S 1) c1057t.values = true := by
  decide +kernel
noncomputable def c1057 : VerifiedNonhalting4 := ⟨c1057M,
  GhostNGram.check_neverHalts c1057M c1057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1057t_closed)⟩
noncomputable def c1058M : Machine 4 := unpackMachine4 3650399217
noncomputable def c1058t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3c3f30fc8cf33fcf0fd0ff43f100c00f1c0f73fd
noncomputable def c1058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1058t⟩
theorem c1058t_closed : every (GhostNGram.checkLocal c1058M c1058S 1) c1058t.values = true := by
  decide +kernel
noncomputable def c1058 : VerifiedNonhalting4 := ⟨c1058M,
  GhostNGram.check_neverHalts c1058M c1058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1058t_closed)⟩
noncomputable def c1059M : Machine 4 := unpackMachine4 3733599217
noncomputable def c1059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3ccf30fc83ce3fcf33dc3f40f100c0330c0f73fd
noncomputable def c1059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1059t⟩
theorem c1059t_closed : every (GhostNGram.checkLocal c1059M c1059S 1) c1059t.values = true := by
  decide +kernel
noncomputable def c1059 : VerifiedNonhalting4 := ⟨c1059M,
  GhostNGram.check_neverHalts c1059M c1059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1059t_closed)⟩
noncomputable def c1060M : Machine 4 := unpackMachine4 3765599217
noncomputable def c1060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccf3f3ccf30fc83fe3fcf03dc3f40f100c03f00fc73fd
noncomputable def c1060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1060t⟩
theorem c1060t_closed : every (GhostNGram.checkLocal c1060M c1060S 1) c1060t.values = true := by
  decide +kernel
noncomputable def c1060 : VerifiedNonhalting4 := ⟨c1060M,
  GhostNGram.check_neverHalts c1060M c1060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1060t_closed)⟩
noncomputable def c1061M : Machine 4 := unpackMachine4 3845447217
noncomputable def c1061t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fff2c038ccf0fcb3f200c00f1c3c4ff2
noncomputable def c1061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1061t⟩
theorem c1061t_closed : every (GhostNGram.checkLocal c1061M c1061S 1) c1061t.values = true := by
  decide +kernel
noncomputable def c1061 : VerifiedNonhalting4 := ⟨c1061M,
  GhostNGram.check_neverHalts c1061M c1061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1061t_closed)⟩
noncomputable def c1062M : Machine 4 := unpackMachine4 3912663217
noncomputable def c1062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3cb0cd00340cdc0cb0f133c403100c303003c7cf1
noncomputable def c1062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfff38c03303c3cecf3bff2cfc8ff2c038fce
noncomputable def c1062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1062tl c1062tr
noncomputable def c1062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1062t⟩
theorem c1062tl_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tl.values = true := by
  decide +kernel
theorem c1062tr_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062tr.values = true := by
  decide +kernel
theorem c1062t_closed : every (GhostNGram.checkLocal c1062M c1062S 1) c1062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1062tl c1062tr (by decide +kernel) c1062tl_closed c1062tr_closed
noncomputable def c1062 : VerifiedNonhalting4 := ⟨c1062M,
  GhostNGram.check_neverHalts c1062M c1062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1062t_closed)⟩
noncomputable def c1063M : Machine 4 := unpackMachine4 3912671217
noncomputable def c1063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f20fcb03203370cd03cb0f133c403100c303003c7cf1
noncomputable def c1063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfff38c03303c3cecf3800e3fcbff2c038fce
noncomputable def c1063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1063tl c1063tr
noncomputable def c1063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1063t⟩
theorem c1063tl_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tl.values = true := by
  decide +kernel
theorem c1063tr_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063tr.values = true := by
  decide +kernel
theorem c1063t_closed : every (GhostNGram.checkLocal c1063M c1063S 1) c1063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1063tl c1063tr (by decide +kernel) c1063tl_closed c1063tr_closed
noncomputable def c1063 : VerifiedNonhalting4 := ⟨c1063M,
  GhostNGram.check_neverHalts c1063M c1063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1063t_closed)⟩
noncomputable def c1064M : Machine 4 := unpackMachine4 3912679217
noncomputable def c1064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf2c3c803203370cdc0cb0f133c403100c303003c7cf1
noncomputable def c1064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33c00fff38c03303c3cecf3bff2cfc8ff2c038fce
noncomputable def c1064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1064tl c1064tr
noncomputable def c1064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1064t⟩
theorem c1064tl_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tl.values = true := by
  decide +kernel
theorem c1064tr_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064tr.values = true := by
  decide +kernel
theorem c1064t_closed : every (GhostNGram.checkLocal c1064M c1064S 1) c1064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1064tl c1064tr (by decide +kernel) c1064tl_closed c1064tr_closed
noncomputable def c1064 : VerifiedNonhalting4 := ⟨c1064M,
  GhostNGram.check_neverHalts c1064M c1064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1064t_closed)⟩
noncomputable def c1065M : Machine 4 := unpackMachine4 3912695217
noncomputable def c1065tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x300cdcf3c400cdc33c730f1033c43cf1c03c70031003c40330000c0c03030cc030f1
noncomputable def c1065tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33ccfcc33c3ccfcc03cc3cecc00c30cf30c38c3f230038c0f2c3334c03200fc803ce
noncomputable def c1065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1065tl c1065tr
noncomputable def c1065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1065t⟩
theorem c1065tl_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tl.values = true := by
  decide +kernel
theorem c1065tr_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065tr.values = true := by
  decide +kernel
theorem c1065t_closed : every (GhostNGram.checkLocal c1065M c1065S 2) c1065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1065tl c1065tr (by decide +kernel) c1065tl_closed c1065tr_closed
noncomputable def c1065 : VerifiedNonhalting4 := ⟨c1065M,
  GhostNGram.check_neverHalts c1065M c1065S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1065t_closed)⟩
noncomputable def c1066M : Machine 4 := unpackMachine4 3912703217
noncomputable def c1066tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf2303cbc0f2c033730f100334c032003c4c331f0cc70031000c0c03000cc430f1
noncomputable def c1066tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcc3c30cf0cc3f3003cc03cf30f30f38c00e00f3bfcf2cf3c8fcf200fcbc3ce
noncomputable def c1066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c1066tl c1066tr
noncomputable def c1066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c1066t⟩
theorem c1066tl_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tl.values = true := by
  decide +kernel
theorem c1066tr_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066tr.values = true := by
  decide +kernel
theorem c1066t_closed : every (GhostNGram.checkLocal c1066M c1066S 2) c1066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c1066tl c1066tr (by decide +kernel) c1066tl_closed c1066tr_closed
noncomputable def c1066 : VerifiedNonhalting4 := ⟨c1066M,
  GhostNGram.check_neverHalts c1066M c1066S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1066t_closed)⟩
noncomputable def c1067M : Machine 4 := unpackMachine4 3912719217
noncomputable def c1067tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c403103c70f1c3c03f000c303003c33f0
noncomputable def c1067tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c83cdcf3703200340cdcfc4ff1ffc70cd
noncomputable def c1067tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1067tll c1067tlr
noncomputable def c1067trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce000c3cecf38fceffcb00e0fcb3f23fcb0ce
noncomputable def c1067trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcf3c0ff03300c303cc0cc0f
noncomputable def c1067tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12291) c1067trl c1067trr
noncomputable def c1067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1067tl c1067tr
noncomputable def c1067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1067t⟩
theorem c1067tll_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tll.values = true := by
  decide +kernel
theorem c1067tlr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tlr.values = true := by
  decide +kernel
theorem c1067tl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1067tll c1067tlr (by decide +kernel) c1067tll_closed c1067tlr_closed
theorem c1067trl_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067trl.values = true := by
  decide +kernel
theorem c1067trr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067trr.values = true := by
  decide +kernel
theorem c1067tr_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12291) c1067trl c1067trr (by decide +kernel) c1067trl_closed c1067trr_closed
theorem c1067t_closed : every (GhostNGram.checkLocal c1067M c1067S 1) c1067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1067tl c1067tr (by decide +kernel) c1067tl_closed c1067tr_closed
noncomputable def c1067 : VerifiedNonhalting4 := ⟨c1067M,
  GhostNGram.check_neverHalts c1067M c1067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1067t_closed)⟩
noncomputable def c1068M : Machine 4 := unpackMachine4 3912743217
noncomputable def c1068tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c40f1c3c4c3100c303000c7c31
noncomputable def c1068tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3cb03203c80fd00f703d30f70fd
noncomputable def c1068tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1068tll c1068tlr
noncomputable def c1068tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc0f333ffcecf38fce300fccec338ccec03b3f23fcbff203383ce
noncomputable def c1068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1068tl c1068tr
noncomputable def c1068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1068t⟩
theorem c1068tll_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tll.values = true := by
  decide +kernel
theorem c1068tlr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tlr.values = true := by
  decide +kernel
theorem c1068tl_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1068tll c1068tlr (by decide +kernel) c1068tll_closed c1068tlr_closed
theorem c1068tr_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068tr.values = true := by
  decide +kernel
theorem c1068t_closed : every (GhostNGram.checkLocal c1068M c1068S 1) c1068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1068tl c1068tr (by decide +kernel) c1068tl_closed c1068tr_closed
noncomputable def c1068 : VerifiedNonhalting4 := ⟨c1068M,
  GhostNGram.check_neverHalts c1068M c1068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1068t_closed)⟩
noncomputable def c1069M : Machine 4 := unpackMachine4 3912751217
noncomputable def c1069tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cf2c3c8cf2c0c80fdc3f40f233c40f1c3c403100c3030c0c7cf1
noncomputable def c1069tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf303ffce300fc0fcf38c0e0f3bff2cfc8ff2c038fce
noncomputable def c1069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1069tl c1069tr
noncomputable def c1069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1069t⟩
theorem c1069tl_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tl.values = true := by
  decide +kernel
theorem c1069tr_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069tr.values = true := by
  decide +kernel
theorem c1069t_closed : every (GhostNGram.checkLocal c1069M c1069S 1) c1069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1069tl c1069tr (by decide +kernel) c1069tl_closed c1069tr_closed
noncomputable def c1069 : VerifiedNonhalting4 := ⟨c1069M,
  GhostNGram.check_neverHalts c1069M c1069S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1069t_closed)⟩
noncomputable def c1070M : Machine 4 := unpackMachine4 3912759217
noncomputable def c1070tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f203f70fdc0cb0f133c403100c303003c7cf1
noncomputable def c1070tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfff38c03303c3cecf3bff2cfc8ff2c038fce
noncomputable def c1070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1070tl c1070tr
noncomputable def c1070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1070t⟩
theorem c1070tl_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tl.values = true := by
  decide +kernel
theorem c1070tr_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070tr.values = true := by
  decide +kernel
theorem c1070t_closed : every (GhostNGram.checkLocal c1070M c1070S 1) c1070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1070tl c1070tr (by decide +kernel) c1070tl_closed c1070tr_closed
noncomputable def c1070 : VerifiedNonhalting4 := ⟨c1070M,
  GhostNGram.check_neverHalts c1070M c1070S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1070t_closed)⟩
noncomputable def c1071M : Machine 4 := unpackMachine4 3912775217
noncomputable def c1071tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf103fc0cff0c00c403f0000c0c030303c0c3f0
noncomputable def c1071tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fdcffc7003d003f40ff1cc3c433f1ccfc43ff1
noncomputable def c1071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12529) c1071tll c1071tlr
noncomputable def c1071trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ce00fc80ff230038c032c0ff40ffdc3ff4c0f2
noncomputable def c1071trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3c30cf0cf3f300330f380fce33f3b300f
noncomputable def c1071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c1071trl c1071trr
noncomputable def c1071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1071tl c1071tr
noncomputable def c1071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1071t⟩
theorem c1071tll_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tll.values = true := by
  decide +kernel
theorem c1071tlr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tlr.values = true := by
  decide +kernel
theorem c1071tl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12529) c1071tll c1071tlr (by decide +kernel) c1071tll_closed c1071tlr_closed
theorem c1071trl_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071trl.values = true := by
  decide +kernel
theorem c1071trr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071trr.values = true := by
  decide +kernel
theorem c1071tr_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c1071trl c1071trr (by decide +kernel) c1071trl_closed c1071trr_closed
theorem c1071t_closed : every (GhostNGram.checkLocal c1071M c1071S 2) c1071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1071tl c1071tr (by decide +kernel) c1071tl_closed c1071tr_closed
noncomputable def c1071 : VerifiedNonhalting4 := ⟨c1071M,
  GhostNGram.check_neverHalts c1071M c1071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1071t_closed)⟩
noncomputable def c1072M : Machine 4 := unpackMachine4 3912783217
noncomputable def c1072tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc4cf1f3c40f100c303000c70f1
noncomputable def c1072tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0c83fdcff40fd3fc7ff100f70fd
noncomputable def c1072tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c1072tll c1072tlr
noncomputable def c1072trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3b00ec338ff2c3c83f2cfcbff2
noncomputable def c1072trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3cc0f3f3bfce300cccf
noncomputable def c1072tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13262) c1072trl c1072trr
noncomputable def c1072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1072tl c1072tr
noncomputable def c1072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1072t⟩
theorem c1072tll_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tll.values = true := by
  decide +kernel
theorem c1072tlr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tlr.values = true := by
  decide +kernel
theorem c1072tl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c1072tll c1072tlr (by decide +kernel) c1072tll_closed c1072tlr_closed
theorem c1072trl_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072trl.values = true := by
  decide +kernel
theorem c1072trr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072trr.values = true := by
  decide +kernel
theorem c1072tr_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13262) c1072trl c1072trr (by decide +kernel) c1072trl_closed c1072trr_closed
theorem c1072t_closed : every (GhostNGram.checkLocal c1072M c1072S 1) c1072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1072tl c1072tr (by decide +kernel) c1072tl_closed c1072tr_closed
noncomputable def c1072 : VerifiedNonhalting4 := ⟨c1072M,
  GhostNGram.check_neverHalts c1072M c1072S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1072t_closed)⟩
noncomputable def c1073M : Machine 4 := unpackMachine4 3912791217
noncomputable def c1073tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f203f70fdc0cb0f133c403100c303003c7cf1
noncomputable def c1073tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfff38c03303c3cecf3bff2cfc8ff2c038fce
noncomputable def c1073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1073tl c1073tr
noncomputable def c1073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1073t⟩
theorem c1073tl_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tl.values = true := by
  decide +kernel
theorem c1073tr_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073tr.values = true := by
  decide +kernel
theorem c1073t_closed : every (GhostNGram.checkLocal c1073M c1073S 1) c1073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1073tl c1073tr (by decide +kernel) c1073tl_closed c1073tr_closed
noncomputable def c1073 : VerifiedNonhalting4 := ⟨c1073M,
  GhostNGram.check_neverHalts c1073M c1073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1073t_closed)⟩
noncomputable def c1074M : Machine 4 := unpackMachine4 3976647217
noncomputable def c1074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c80f2c3c8cf203c70f100c0031c0c7032
noncomputable def c1074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333f00ecfc8ff2ffc8c03
noncomputable def c1074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1074tl c1074tr
noncomputable def c1074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1074t⟩
theorem c1074tl_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tl.values = true := by
  decide +kernel
theorem c1074tr_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074tr.values = true := by
  decide +kernel
theorem c1074t_closed : every (GhostNGram.checkLocal c1074M c1074S 1) c1074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1074tl c1074tr (by decide +kernel) c1074tl_closed c1074tr_closed
noncomputable def c1074 : VerifiedNonhalting4 := ⟨c1074M,
  GhostNGram.check_neverHalts c1074M c1074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1074t_closed)⟩
noncomputable def c1075M : Machine 4 := unpackMachine4 4040647217
noncomputable def c1075t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc0f333f00e3fcbff2300c3f203cb0f2c3c403000c40f1c0cb3f2
noncomputable def c1075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1075t⟩
theorem c1075t_closed : every (GhostNGram.checkLocal c1075M c1075S 1) c1075t.values = true := by
  decide +kernel
noncomputable def c1075 : VerifiedNonhalting4 := ⟨c1075M,
  GhostNGram.check_neverHalts c1075M c1075S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1075t_closed)⟩
noncomputable def c1076M : Machine 4 := unpackMachine4 4104647217
noncomputable def c1076tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f203cb0f20fcb0f100c003103c7032
noncomputable def c1076tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333f003ffcb00e000cc03
noncomputable def c1076t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c1076tl c1076tr
noncomputable def c1076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1076t⟩
theorem c1076tl_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tl.values = true := by
  decide +kernel
theorem c1076tr_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076tr.values = true := by
  decide +kernel
theorem c1076t_closed : every (GhostNGram.checkLocal c1076M c1076S 1) c1076t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c1076tl c1076tr (by decide +kernel) c1076tl_closed c1076tr_closed
noncomputable def c1076 : VerifiedNonhalting4 := ⟨c1076M,
  GhostNGram.check_neverHalts c1076M c1076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1076t_closed)⟩
noncomputable def c1077M : Machine 4 := unpackMachine4 4232647237
noncomputable def c1077tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c3c703203c803100c000cc0300f1
noncomputable def c1077tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333f00ecfc8ff2ffc8c03
noncomputable def c1077t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1077tl c1077tr
noncomputable def c1077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1077t⟩
theorem c1077tl_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tl.values = true := by
  decide +kernel
theorem c1077tr_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077tr.values = true := by
  decide +kernel
theorem c1077t_closed : every (GhostNGram.checkLocal c1077M c1077S 1) c1077t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1077tl c1077tr (by decide +kernel) c1077tl_closed c1077tr_closed
noncomputable def c1077 : VerifiedNonhalting4 := ⟨c1077M,
  GhostNGram.check_neverHalts c1077M c1077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1077t_closed)⟩
noncomputable def c1078M : Machine 4 := unpackMachine4 4232647257
noncomputable def c1078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c3c703203c803100c000cc0300f1
noncomputable def c1078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333f00ecfc8ff2ffc8c03
noncomputable def c1078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1078tl c1078tr
noncomputable def c1078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1078t⟩
theorem c1078tl_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tl.values = true := by
  decide +kernel
theorem c1078tr_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078tr.values = true := by
  decide +kernel
theorem c1078t_closed : every (GhostNGram.checkLocal c1078M c1078S 1) c1078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1078tl c1078tr (by decide +kernel) c1078tl_closed c1078tr_closed
noncomputable def c1078 : VerifiedNonhalting4 := ⟨c1078M,
  GhostNGram.check_neverHalts c1078M c1078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1078t_closed)⟩
noncomputable def c1079M : Machine 4 := unpackMachine4 4232647277
noncomputable def c1079tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf2c3c4032c0c803100c000cc0300f1
noncomputable def c1079tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf300cc0f333fff20fcb3f23fcb00e
noncomputable def c1079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1079tl c1079tr
noncomputable def c1079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1079t⟩
theorem c1079tl_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tl.values = true := by
  decide +kernel
theorem c1079tr_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079tr.values = true := by
  decide +kernel
theorem c1079t_closed : every (GhostNGram.checkLocal c1079M c1079S 1) c1079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1079tl c1079tr (by decide +kernel) c1079tl_closed c1079tr_closed
noncomputable def c1079 : VerifiedNonhalting4 := ⟨c1079M,
  GhostNGram.check_neverHalts c1079M c1079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1079t_closed)⟩
noncomputable def c1080M : Machine 4 := unpackMachine4 4232647377
noncomputable def c1080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30f2f0c80f2c0cb0f100c8c32c0c7c0c00c700c00c000c30300f1
noncomputable def c1080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff03cccff00fc0e300cc0fc03bff2003b3f2f3c83f23fc8c0e
noncomputable def c1080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1080tl c1080tr
noncomputable def c1080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1080t⟩
theorem c1080tl_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tl.values = true := by
  decide +kernel
theorem c1080tr_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080tr.values = true := by
  decide +kernel
theorem c1080t_closed : every (GhostNGram.checkLocal c1080M c1080S 1) c1080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1080tl c1080tr (by decide +kernel) c1080tl_closed c1080tr_closed
noncomputable def c1080 : VerifiedNonhalting4 := ⟨c1080M,
  GhostNGram.check_neverHalts c1080M c1080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1080t_closed)⟩
noncomputable def c1081M : Machine 4 := unpackMachine4 4232647397
noncomputable def c1081t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc03c30cf0c00cc00e0000f3003303c800f1300c8c00c000c0000cc00c403f2
noncomputable def c1081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c1081t⟩
theorem c1081t_closed : every (GhostNGram.checkLocal c1081M c1081S 2) c1081t.values = true := by
  decide +kernel
noncomputable def c1081 : VerifiedNonhalting4 := ⟨c1081M,
  GhostNGram.check_neverHalts c1081M c1081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1081t_closed)⟩
noncomputable def c1082M : Machine 4 := unpackMachine4 4232647477
noncomputable def c1082tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0c80f1c3c703230f3c3c00c003cc0f0031
noncomputable def c1082tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cc03f00cc0f3fcbff2c3c83f2cfcb00e
noncomputable def c1082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c1082tl c1082tr
noncomputable def c1082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1082t⟩
theorem c1082tl_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tl.values = true := by
  decide +kernel
theorem c1082tr_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082tr.values = true := by
  decide +kernel
theorem c1082t_closed : every (GhostNGram.checkLocal c1082M c1082S 1) c1082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c1082tl c1082tr (by decide +kernel) c1082tl_closed c1082tr_closed
noncomputable def c1082 : VerifiedNonhalting4 := ⟨c1082M,
  GhostNGram.check_neverHalts c1082M c1082S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1082t_closed)⟩
noncomputable def c1083M : Machine 4 := unpackMachine4 4232647497
noncomputable def c1083tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c3c703203c803100c003cc0f00f1
noncomputable def c1083tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333f00ecfc8ff2ffc8c03
noncomputable def c1083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1083tl c1083tr
noncomputable def c1083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1083t⟩
theorem c1083tl_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tl.values = true := by
  decide +kernel
theorem c1083tr_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083tr.values = true := by
  decide +kernel
theorem c1083t_closed : every (GhostNGram.checkLocal c1083M c1083S 1) c1083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1083tl c1083tr (by decide +kernel) c1083tl_closed c1083tr_closed
noncomputable def c1083 : VerifiedNonhalting4 := ⟨c1083M,
  GhostNGram.check_neverHalts c1083M c1083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1083t_closed)⟩
noncomputable def c1084M : Machine 4 := unpackMachine4 4232647577
noncomputable def c1084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cb03203cb0f200c40f100c003cc0f30f1
noncomputable def c1084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccfffcb00e0fcb3f23fc8c03
noncomputable def c1084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c1084tl c1084tr
noncomputable def c1084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1084t⟩
theorem c1084tl_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tl.values = true := by
  decide +kernel
theorem c1084tr_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084tr.values = true := by
  decide +kernel
theorem c1084t_closed : every (GhostNGram.checkLocal c1084M c1084S 1) c1084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c1084tl c1084tr (by decide +kernel) c1084tl_closed c1084tr_closed
noncomputable def c1084 : VerifiedNonhalting4 := ⟨c1084M,
  GhostNGram.check_neverHalts c1084M c1084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1084t_closed)⟩
noncomputable def c1085M : Machine 4 := unpackMachine4 4232647597
noncomputable def c1085tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f200fcb0cf1c03c40cf1300c8c33cc00c4c03c000c0033000cf000f1
noncomputable def c1085tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccfcf33c30cfcf30f300fcc33f30c30330f300330038c30e0c30c3cc3
noncomputable def c1085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50162) c1085tl c1085tr
noncomputable def c1085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1085t⟩
theorem c1085tl_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085tl.values = true := by
  decide +kernel
theorem c1085tr_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085tr.values = true := by
  decide +kernel
theorem c1085t_closed : every (GhostNGram.checkLocal c1085M c1085S 2) c1085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50162) c1085tl c1085tr (by decide +kernel) c1085tl_closed c1085tr_closed
noncomputable def c1085 : VerifiedNonhalting4 := ⟨c1085M,
  GhostNGram.check_neverHalts c1085M c1085S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1085t_closed)⟩
noncomputable def c1086M : Machine 4 := unpackMachine4 4296655217
noncomputable def c1086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f2c03703203cb0f100c003103c400d
noncomputable def c1086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333f00ecfc8ff2ffc8c03
noncomputable def c1086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c1086tl c1086tr
noncomputable def c1086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1086t⟩
theorem c1086tl_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tl.values = true := by
  decide +kernel
theorem c1086tr_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086tr.values = true := by
  decide +kernel
theorem c1086t_closed : every (GhostNGram.checkLocal c1086M c1086S 1) c1086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c1086tl c1086tr (by decide +kernel) c1086tl_closed c1086tr_closed
noncomputable def c1086 : VerifiedNonhalting4 := ⟨c1086M,
  GhostNGram.check_neverHalts c1086M c1086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1086t_closed)⟩
noncomputable def c1087M : Machine 4 := unpackMachine4 4296695217
noncomputable def c1087tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x334c0cdc33c700f1033c4c00dc00c43330cccc33030000c0303000cc000f1
noncomputable def c1087tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccfcf33c30cfcc00f300fcc33cc3f230038c0f233334c03200fc8c30e
noncomputable def c1087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1087tl c1087tr
noncomputable def c1087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1087t⟩
theorem c1087tl_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087tl.values = true := by
  decide +kernel
theorem c1087tr_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087tr.values = true := by
  decide +kernel
theorem c1087t_closed : every (GhostNGram.checkLocal c1087M c1087S 2) c1087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1087tl c1087tr (by decide +kernel) c1087tl_closed c1087tr_closed
noncomputable def c1087 : VerifiedNonhalting4 := ⟨c1087M,
  GhostNGram.check_neverHalts c1087M c1087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1087t_closed)⟩
noncomputable def c1088M : Machine 4 := unpackMachine4 4296775217
noncomputable def c1088tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff003fc0cff00ffc330f0000c0c0f00c3c0c3f0
noncomputable def c1088tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fdcffc7003d300f40ff1003c433f1ccfc43ff1
noncomputable def c1088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196657) c1088tll c1088tlr
noncomputable def c1088trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff2300c8c0f200fcb0ffdc0ff4c3fd03ff4cffd
noncomputable def c1088trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcfcc03c30cf0cf3ccfce30338c3ce03f3b3003
noncomputable def c1088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49166) c1088trl c1088trr
noncomputable def c1088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c1088tl c1088tr
noncomputable def c1088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c1088t⟩
theorem c1088tll_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tll.values = true := by
  decide +kernel
theorem c1088tlr_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tlr.values = true := by
  decide +kernel
theorem c1088tl_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196657) c1088tll c1088tlr (by decide +kernel) c1088tll_closed c1088tlr_closed
theorem c1088trl_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088trl.values = true := by
  decide +kernel
theorem c1088trr_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088trr.values = true := by
  decide +kernel
theorem c1088tr_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49166) c1088trl c1088trr (by decide +kernel) c1088trl_closed c1088trr_closed
theorem c1088t_closed : every (GhostNGram.checkLocal c1088M c1088S 2) c1088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c1088tl c1088tr (by decide +kernel) c1088tl_closed c1088tr_closed
noncomputable def c1088 : VerifiedNonhalting4 := ⟨c1088M,
  GhostNGram.check_neverHalts c1088M c1088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1088t_closed)⟩
noncomputable def c1089M : Machine 4 := unpackMachine4 4360647217
noncomputable def c1089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc80f2c3cb0f100c003103c7032
noncomputable def c1089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33cc0f333f00e3fcbff20038c03
noncomputable def c1089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1089tl c1089tr
noncomputable def c1089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1089t⟩
theorem c1089tl_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tl.values = true := by
  decide +kernel
theorem c1089tr_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089tr.values = true := by
  decide +kernel
theorem c1089t_closed : every (GhostNGram.checkLocal c1089M c1089S 1) c1089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1089tl c1089tr (by decide +kernel) c1089tl_closed c1089tr_closed
noncomputable def c1089 : VerifiedNonhalting4 := ⟨c1089M,
  GhostNGram.check_neverHalts c1089M c1089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1089t_closed)⟩
noncomputable def c1090M : Machine 4 := unpackMachine4 4424647217
noncomputable def c1090tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f2c0c80f2c3cb0f100c003103c4032
noncomputable def c1090tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc03cc0f333cc033fcbff2c03800f
noncomputable def c1090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c1090tl c1090tr
noncomputable def c1090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1090t⟩
theorem c1090tl_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tl.values = true := by
  decide +kernel
theorem c1090tr_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090tr.values = true := by
  decide +kernel
theorem c1090t_closed : every (GhostNGram.checkLocal c1090M c1090S 1) c1090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c1090tl c1090tr (by decide +kernel) c1090tl_closed c1090tr_closed
noncomputable def c1090 : VerifiedNonhalting4 := ⟨c1090M,
  GhostNGram.check_neverHalts c1090M c1090S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1090t_closed)⟩
noncomputable def c1091M : Machine 4 := unpackMachine4 4552663217
noncomputable def c1091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8ccdf33703203c70f100c3c3000c700d
noncomputable def c1091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30ccc0f333fff20fcb3f23fcb00e
noncomputable def c1091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1091tl c1091tr
noncomputable def c1091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1091t⟩
theorem c1091tl_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tl.values = true := by
  decide +kernel
theorem c1091tr_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091tr.values = true := by
  decide +kernel
theorem c1091t_closed : every (GhostNGram.checkLocal c1091M c1091S 1) c1091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1091tl c1091tr (by decide +kernel) c1091tl_closed c1091tr_closed
noncomputable def c1091 : VerifiedNonhalting4 := ⟨c1091M,
  GhostNGram.check_neverHalts c1091M c1091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1091t_closed)⟩
noncomputable def c1092M : Machine 4 := unpackMachine4 4552671217
noncomputable def c1092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf23337ccdc0c80f100c3c3000c70f1
noncomputable def c1092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30ccc0f333fff20fcb3f23fcb00e
noncomputable def c1092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1092tl c1092tr
noncomputable def c1092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1092t⟩
theorem c1092tl_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tl.values = true := by
  decide +kernel
theorem c1092tr_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092tr.values = true := by
  decide +kernel
theorem c1092t_closed : every (GhostNGram.checkLocal c1092M c1092S 1) c1092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1092tl c1092tr (by decide +kernel) c1092tl_closed c1092tr_closed
noncomputable def c1092 : VerifiedNonhalting4 := ⟨c1092M,
  GhostNGram.check_neverHalts c1092M c1092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1092t_closed)⟩
noncomputable def c1093M : Machine 4 := unpackMachine4 4552679217
noncomputable def c1093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbccd00cb03203c70f100c3c3000c4ccd
noncomputable def c1093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f00f303cccfffcb00e0fcb3f23fc8c33
noncomputable def c1093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12530) c1093tl c1093tr
noncomputable def c1093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1093t⟩
theorem c1093tl_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tl.values = true := by
  decide +kernel
theorem c1093tr_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093tr.values = true := by
  decide +kernel
theorem c1093t_closed : every (GhostNGram.checkLocal c1093M c1093S 1) c1093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12530) c1093tl c1093tr (by decide +kernel) c1093tl_closed c1093tr_closed
noncomputable def c1093 : VerifiedNonhalting4 := ⟨c1093M,
  GhostNGram.check_neverHalts c1093M c1093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1093t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
