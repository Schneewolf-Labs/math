import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part078
noncomputable def c539M : Machine 4 := unpackMachine4 21797439367
noncomputable def c539tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc7f0cf333fccf303fc00003c00fc03c0c
noncomputable def c539tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cf8cfe3ff83f230f4f3d03c8c3e
noncomputable def c539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c539tl c539tr
noncomputable def c539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c539t⟩
theorem c539tl_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tl.values = true := by
  decide +kernel
theorem c539tr_closed : every (GhostNGram.checkLocal c539M c539S 1) c539tr.values = true := by
  decide +kernel
theorem c539t_closed : every (GhostNGram.checkLocal c539M c539S 1) c539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c539tl c539tr (by decide +kernel) c539tl_closed c539tr_closed
noncomputable def c539 : VerifiedNonhalting4 := ⟨c539M,
  GhostNGram.check_neverHalts c539M c539S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c539t_closed)⟩
noncomputable def c540M : Machine 4 := unpackMachine4 21797439427
noncomputable def c540tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x7de2b6aeed2f1bb56d8ac7de2042eed2378810bbb48de20001082f1b80088ac0000000040007780004087de20001082f1ba16d8ac
noncomputable def c540tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x38008abd00000008a0400022b32810000dacca04efba16d8d401de0456f30077adb5bcc3bee0022350efbb56d8d4
noncomputable def c540tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2437576047540) c540tll c540tlr
noncomputable def c540trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xe0009e5af1bb56d5c500000114e0800056653823bee85b5716f1ba16d5c5000ed5b6af4efb80085c5bc6e0021714efbb56d5c5
noncomputable def c540trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2378adab6df8de2042db7c077adab6df7de2b6adb7c077810b6df000edacde58000011599f0000b6d667df78810b6df
noncomputable def c540tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 975910806) c540trl c540trr
noncomputable def c540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 974576317) c540tl c540tr
noncomputable def c540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xb6d408ab6b34566d5b50b6adab021600200010000), (unpackWindows 7 3 5 0x178dcefbc6f17de203bc0038000), c540t⟩
theorem c540tll_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tll.values = true := by
  decide +kernel
theorem c540tlr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tlr.values = true := by
  decide +kernel
theorem c540tl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2437576047540) c540tll c540tlr (by decide +kernel) c540tll_closed c540tlr_closed
theorem c540trl_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trl.values = true := by
  decide +kernel
theorem c540trr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540trr.values = true := by
  decide +kernel
theorem c540tr_closed : every (GhostNGram.checkLocal c540M c540S 2) c540tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 975910806) c540trl c540trr (by decide +kernel) c540trl_closed c540trr_closed
theorem c540t_closed : every (GhostNGram.checkLocal c540M c540S 2) c540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 974576317) c540tl c540tr (by decide +kernel) c540tl_closed c540tr_closed
noncomputable def c540 : VerifiedNonhalting4 := ⟨c540M,
  GhostNGram.check_neverHalts c540M c540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c540t_closed)⟩
noncomputable def c541M : Machine 4 := unpackMachine4 21797439447
noncomputable def c541tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3f433fd03fc4303dfc0f4fffc000c4f0fc00000f0003cff003f1
noncomputable def c541tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff003fcf0ff3cffc303e0cff800f20fff7fffd03fc83ffe
noncomputable def c541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c541tl c541tr
noncomputable def c541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c541t⟩
theorem c541tl_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tl.values = true := by
  decide +kernel
theorem c541tr_closed : every (GhostNGram.checkLocal c541M c541S 2) c541tr.values = true := by
  decide +kernel
theorem c541t_closed : every (GhostNGram.checkLocal c541M c541S 2) c541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c541tl c541tr (by decide +kernel) c541tl_closed c541tr_closed
noncomputable def c541 : VerifiedNonhalting4 := ⟨c541M,
  GhostNGram.check_neverHalts c541M c541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c541t_closed)⟩
noncomputable def c542M : Machine 4 := unpackMachine4 21797439467
noncomputable def c542tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1db35ceb11b57cd73aac7d5f35ceab00768113ac47d5e0001081b578113aac0000000040007680004086d5e0001081f578113aac
noncomputable def c542tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2afaa26b9bd3b6a00226f6afa80089bd3b6a89ae6f4003a26b9b5000089c4a040002e71281000e00226d4003ae6b9b5
noncomputable def c542tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 8833) c542tll c542tlr
noncomputable def c542trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xabea89adf38eda80087ceabea0021f38edaa26b7ce000e0009a58003a271696abeab9ae6f4000004538200013894e08003ae71696
noncomputable def c542trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f57cd735d77d5e044d75c076cd735d76d5f35cd75c07681135d7abeab9adf38000011389f000135ce27db5781135d7
noncomputable def c542tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020774496206) c542trl c542trr
noncomputable def c542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1020774496701) c542tl c542tr
noncomputable def c542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4d730226b9c5138ae6b44d600200010000), (unpackWindows 7 3 5 0x157d4edabeaf6d5e03b40038000), c542t⟩
theorem c542tll_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tll.values = true := by
  decide +kernel
theorem c542tlr_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tlr.values = true := by
  decide +kernel
theorem c542tl_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 8833) c542tll c542tlr (by decide +kernel) c542tll_closed c542tlr_closed
theorem c542trl_closed : every (GhostNGram.checkLocal c542M c542S 2) c542trl.values = true := by
  decide +kernel
theorem c542trr_closed : every (GhostNGram.checkLocal c542M c542S 2) c542trr.values = true := by
  decide +kernel
theorem c542tr_closed : every (GhostNGram.checkLocal c542M c542S 2) c542tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020774496206) c542trl c542trr (by decide +kernel) c542trl_closed c542trr_closed
theorem c542t_closed : every (GhostNGram.checkLocal c542M c542S 2) c542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1020774496701) c542tl c542tr (by decide +kernel) c542tl_closed c542tr_closed
noncomputable def c542 : VerifiedNonhalting4 := ⟨c542M,
  GhostNGram.check_neverHalts c542M c542S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c542t_closed)⟩
noncomputable def c543M : Machine 4 := unpackMachine4 21797439527
noncomputable def c543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffcfcf0cfcf3f03c0ff03f000003c00f303c3c
noncomputable def c543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff80ff30f8f3e33f8f3d03c83f100c433130f43f2
noncomputable def c543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c543tl c543tr
noncomputable def c543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c543t⟩
theorem c543tl_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tl.values = true := by
  decide +kernel
theorem c543tr_closed : every (GhostNGram.checkLocal c543M c543S 1) c543tr.values = true := by
  decide +kernel
theorem c543t_closed : every (GhostNGram.checkLocal c543M c543S 1) c543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c543tl c543tr (by decide +kernel) c543tl_closed c543tr_closed
noncomputable def c543 : VerifiedNonhalting4 := ⟨c543M,
  GhostNGram.check_neverHalts c543M c543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c543t_closed)⟩
noncomputable def c544M : Machine 4 := unpackMachine4 21797439547
noncomputable def c544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f40310fc7cfc0003c00f0f3ffc
noncomputable def c544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fcc3e3ff40f20fc8cfe
noncomputable def c544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c544tl c544tr
noncomputable def c544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c544t⟩
theorem c544tl_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tl.values = true := by
  decide +kernel
theorem c544tr_closed : every (GhostNGram.checkLocal c544M c544S 1) c544tr.values = true := by
  decide +kernel
theorem c544t_closed : every (GhostNGram.checkLocal c544M c544S 1) c544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c544tl c544tr (by decide +kernel) c544tl_closed c544tr_closed
noncomputable def c544 : VerifiedNonhalting4 := ⟨c544M,
  GhostNGram.check_neverHalts c544M c544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c544t_closed)⟩
noncomputable def c545M : Machine 4 := unpackMachine4 21797439567
noncomputable def c545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff80ff30f80f20fc8cfe0fc7ffc00c7c3c0003c00f3f0c3d
noncomputable def c545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c545t⟩
theorem c545t_closed : every (GhostNGram.checkLocal c545M c545S 1) c545t.values = true := by
  decide +kernel
noncomputable def c545 : VerifiedNonhalting4 := ⟨c545M,
  GhostNGram.check_neverHalts c545M c545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c545t_closed)⟩
noncomputable def c546M : Machine 4 := unpackMachine4 23077439227
noncomputable def c546tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x31f030cccf33300c0003000f000c0c
noncomputable def c546tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3cb0f233cbc3d30c7c3130f40f2
noncomputable def c546tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c546tll c546tlr
noncomputable def c546trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f80fec3f8c3ecfc8ff2ffcbc3e
noncomputable def c546trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ff0ff33ffffe0ffb3fe3ff80ff
noncomputable def c546tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c546trl c546trr
noncomputable def c546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c546tl c546tr
noncomputable def c546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c546t⟩
theorem c546tll_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tll.values = true := by
  decide +kernel
theorem c546tlr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tlr.values = true := by
  decide +kernel
theorem c546tl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c546tll c546tlr (by decide +kernel) c546tll_closed c546tlr_closed
theorem c546trl_closed : every (GhostNGram.checkLocal c546M c546S 1) c546trl.values = true := by
  decide +kernel
theorem c546trr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546trr.values = true := by
  decide +kernel
theorem c546tr_closed : every (GhostNGram.checkLocal c546M c546S 1) c546tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c546trl c546trr (by decide +kernel) c546trl_closed c546trr_closed
theorem c546t_closed : every (GhostNGram.checkLocal c546M c546S 1) c546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c546tl c546tr (by decide +kernel) c546tl_closed c546tr_closed
noncomputable def c546 : VerifiedNonhalting4 := ⟨c546M,
  GhostNGram.check_neverHalts c546M c546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c546t_closed)⟩
noncomputable def c547M : Machine 4 := unpackMachine4 23077439267
noncomputable def c547tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0cb303df00cb3032fc030003100000f0003c030303d
noncomputable def c547tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c0ff0c3fbf0fe003fff3f2003c803f23cfc8303e
noncomputable def c547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c547tl c547tr
noncomputable def c547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcfcc3f00), c547t⟩
theorem c547tl_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tl.values = true := by
  decide +kernel
theorem c547tr_closed : every (GhostNGram.checkLocal c547M c547S 2) c547tr.values = true := by
  decide +kernel
theorem c547t_closed : every (GhostNGram.checkLocal c547M c547S 2) c547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c547tl c547tr (by decide +kernel) c547tl_closed c547tr_closed
noncomputable def c547 : VerifiedNonhalting4 := ⟨c547M,
  GhostNGram.check_neverHalts c547M c547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c547t_closed)⟩
noncomputable def c548M : Machine 4 := unpackMachine4 23077439327
noncomputable def c548t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f80ff03c83f230fbc0c00c400c0003c003030c3d
noncomputable def c548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c548t⟩
theorem c548t_closed : every (GhostNGram.checkLocal c548M c548S 1) c548t.values = true := by
  decide +kernel
noncomputable def c548 : VerifiedNonhalting4 := ⟨c548M,
  GhostNGram.check_neverHalts c548M c548S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c548t_closed)⟩
noncomputable def c549M : Machine 4 := unpackMachine4 23077439347
noncomputable def c549t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f230f8cfe00c4c3d0003c00f0300f2
noncomputable def c549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c549t⟩
theorem c549t_closed : every (GhostNGram.checkLocal c549M c549S 1) c549t.values = true := by
  decide +kernel
noncomputable def c549 : VerifiedNonhalting4 := ⟨c549M,
  GhostNGram.check_neverHalts c549M c549S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c549t_closed)⟩
noncomputable def c550M : Machine 4 := unpackMachine4 23077439367
noncomputable def c550t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f230f8cfe00c4c3d0003c00f0300f2
noncomputable def c550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c550t⟩
theorem c550t_closed : every (GhostNGram.checkLocal c550M c550S 1) c550t.values = true := by
  decide +kernel
noncomputable def c550 : VerifiedNonhalting4 := ⟨c550M,
  GhostNGram.check_neverHalts c550M c550S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c550t_closed)⟩
noncomputable def c551M : Machine 4 := unpackMachine4 23077439387
noncomputable def c551t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fc0ff33f8c3e03f803f03c803130f4c0c0003c00f0303f2
noncomputable def c551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c551t⟩
theorem c551t_closed : every (GhostNGram.checkLocal c551M c551S 1) c551t.values = true := by
  decide +kernel
noncomputable def c551 : VerifiedNonhalting4 := ⟨c551M,
  GhostNGram.check_neverHalts c551M c551S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c551t_closed)⟩
noncomputable def c552M : Machine 4 := unpackMachine4 23077439427
noncomputable def c552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf200c4c3df0f4cfc0003c00f0f3cfc
noncomputable def c552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fc0ff33fcffe30f8cfe0ffbffe
noncomputable def c552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c552tl c552tr
noncomputable def c552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c552t⟩
theorem c552tl_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tl.values = true := by
  decide +kernel
theorem c552tr_closed : every (GhostNGram.checkLocal c552M c552S 1) c552tr.values = true := by
  decide +kernel
theorem c552t_closed : every (GhostNGram.checkLocal c552M c552S 1) c552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c552tl c552tr (by decide +kernel) c552tl_closed c552tr_closed
noncomputable def c552 : VerifiedNonhalting4 := ⟨c552M,
  GhostNGram.check_neverHalts c552M c552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c552t_closed)⟩
noncomputable def c553M : Machine 4 := unpackMachine4 23077439447
noncomputable def c553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cbc3130f7c3d33f3cfc0003c00f0f0031
noncomputable def c553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff80ff33fc3fe30f8cfef3f8ffe
noncomputable def c553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c553tl c553tr
noncomputable def c553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c553t⟩
theorem c553tl_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tl.values = true := by
  decide +kernel
theorem c553tr_closed : every (GhostNGram.checkLocal c553M c553S 1) c553tr.values = true := by
  decide +kernel
theorem c553t_closed : every (GhostNGram.checkLocal c553M c553S 1) c553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c553tl c553tr (by decide +kernel) c553tl_closed c553tr_closed
noncomputable def c553 : VerifiedNonhalting4 := ⟨c553M,
  GhostNGram.check_neverHalts c553M c553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c553t_closed)⟩
noncomputable def c554M : Machine 4 := unpackMachine4 23077439467
noncomputable def c554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c8c3df0f7c3233f3cfc0003c00f0f0031
noncomputable def c554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfffff80ff33fc3fe30fbc3e33f8ffe
noncomputable def c554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c554tl c554tr
noncomputable def c554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c554t⟩
theorem c554tl_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tl.values = true := by
  decide +kernel
theorem c554tr_closed : every (GhostNGram.checkLocal c554M c554S 1) c554tr.values = true := by
  decide +kernel
theorem c554t_closed : every (GhostNGram.checkLocal c554M c554S 1) c554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c554tl c554tr (by decide +kernel) c554tl_closed c554tr_closed
noncomputable def c554 : VerifiedNonhalting4 := ⟨c554M,
  GhostNGram.check_neverHalts c554M c554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c554t_closed)⟩
noncomputable def c555M : Machine 4 := unpackMachine4 23077439527
noncomputable def c555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff0ffcfcf0cfcf3f03c0ff03f000003c00f303c3c
noncomputable def c555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe03fcc3e3cf8cfe3cf40f200c433130f43f2
noncomputable def c555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c555tl c555tr
noncomputable def c555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c555t⟩
theorem c555tl_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tl.values = true := by
  decide +kernel
theorem c555tr_closed : every (GhostNGram.checkLocal c555M c555S 1) c555tr.values = true := by
  decide +kernel
theorem c555t_closed : every (GhostNGram.checkLocal c555M c555S 1) c555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c555tl c555tr (by decide +kernel) c555tl_closed c555tr_closed
noncomputable def c555 : VerifiedNonhalting4 := ⟨c555M,
  GhostNGram.check_neverHalts c555M c555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c555t_closed)⟩
noncomputable def c556M : Machine 4 := unpackMachine4 23077439547
noncomputable def c556t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffcffe03fcc3e03c83f233f8cfd00c4c3df3f0000f003c3cfff0ffd
noncomputable def c556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c556t⟩
theorem c556t_closed : every (GhostNGram.checkLocal c556M c556S 1) c556t.values = true := by
  decide +kernel
noncomputable def c556 : VerifiedNonhalting4 := ⟨c556M,
  GhostNGram.check_neverHalts c556M c556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c556t_closed)⟩
noncomputable def c557M : Machine 4 := unpackMachine4 23077439567
noncomputable def c557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f230f8cfe00c4c3d0003c00f0f00f2
noncomputable def c557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c557t⟩
theorem c557t_closed : every (GhostNGram.checkLocal c557M c557S 1) c557t.values = true := by
  decide +kernel
noncomputable def c557 : VerifiedNonhalting4 := ⟨c557M,
  GhostNGram.check_neverHalts c557M c557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c557t_closed)⟩
noncomputable def c558M : Machine 4 := unpackMachine4 23077439587
noncomputable def c558tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3d3ff3ffc00c4cfc0003c00f0f3cfc
noncomputable def c558tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fccff0ffc3fe0fc8c3e33f8ffe
noncomputable def c558t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c558tl c558tr
noncomputable def c558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c558t⟩
theorem c558tl_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tl.values = true := by
  decide +kernel
theorem c558tr_closed : every (GhostNGram.checkLocal c558M c558S 1) c558tr.values = true := by
  decide +kernel
theorem c558t_closed : every (GhostNGram.checkLocal c558M c558S 1) c558t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c558tl c558tr (by decide +kernel) c558tl_closed c558tr_closed
noncomputable def c558 : VerifiedNonhalting4 := ⟨c558M,
  GhostNGram.check_neverHalts c558M c558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c558t_closed)⟩
noncomputable def c559M : Machine 4 := unpackMachine4 24741439207
noncomputable def c559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0ff30f8f3d03c8f3e00c7cc0ff003000003c00fc00c3d
noncomputable def c559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c559t⟩
theorem c559t_closed : every (GhostNGram.checkLocal c559M c559S 1) c559t.values = true := by
  decide +kernel
noncomputable def c559 : VerifiedNonhalting4 := ⟨c559M,
  GhostNGram.check_neverHalts c559M c559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c559t_closed)⟩
noncomputable def c560M : Machine 4 := unpackMachine4 24805439207
noncomputable def c560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c0ff30f8f3d03c8f3e0cc7fc000c7f000003c00f300c3d
noncomputable def c560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c560t⟩
theorem c560t_closed : every (GhostNGram.checkLocal c560M c560S 1) c560t.values = true := by
  decide +kernel
noncomputable def c560 : VerifiedNonhalting4 := ⟨c560M,
  GhostNGram.check_neverHalts c560M c560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c560t_closed)⟩
noncomputable def c561M : Machine 4 := unpackMachine4 25381439207
noncomputable def c561t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff3cf83f303c8c3d3cf4c3e00c43c0ff03f000003c00f300331
noncomputable def c561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c561t⟩
theorem c561t_closed : every (GhostNGram.checkLocal c561M c561S 1) c561t.values = true := by
  decide +kernel
noncomputable def c561 : VerifiedNonhalting4 := ⟨c561M,
  GhostNGram.check_neverHalts c561M c561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c561t_closed)⟩
noncomputable def c562M : Machine 4 := unpackMachine4 2408519207
noncomputable def c562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cbc0d3337ccdf0c4cf10000031c0c7cf1
noncomputable def c562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3033c03f3fe3ffbffe33fbcfef3c8c3ef0f83fe
noncomputable def c562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c562tl c562tr
noncomputable def c562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c562t⟩
theorem c562tl_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tl.values = true := by
  decide +kernel
theorem c562tr_closed : every (GhostNGram.checkLocal c562M c562S 1) c562tr.values = true := by
  decide +kernel
theorem c562t_closed : every (GhostNGram.checkLocal c562M c562S 1) c562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c562tl c562tr (by decide +kernel) c562tl_closed c562tr_closed
noncomputable def c562 : VerifiedNonhalting4 := ⟨c562M,
  GhostNGram.check_neverHalts c562M c562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c562t_closed)⟩
noncomputable def c563M : Machine 4 := unpackMachine4 15208519207
noncomputable def c563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3cbccd03cbc0d003700d3334cf103c70f1c0c40003000031f0c7cf1
noncomputable def c563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fc033c0ccffe0ffb3fefff8cfe30fbc3e3fcbcf20fcb3f2ffcbcfe
noncomputable def c563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c563tl c563tr
noncomputable def c563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c563t⟩
theorem c563tl_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tl.values = true := by
  decide +kernel
theorem c563tr_closed : every (GhostNGram.checkLocal c563M c563S 1) c563tr.values = true := by
  decide +kernel
theorem c563t_closed : every (GhostNGram.checkLocal c563M c563S 1) c563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c563tl c563tr (by decide +kernel) c563tl_closed c563tr_closed
noncomputable def c563 : VerifiedNonhalting4 := ⟨c563M,
  GhostNGram.check_neverHalts c563M c563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c563t_closed)⟩
noncomputable def c564M : Machine 4 := unpackMachine4 1320535387
noncomputable def c564t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c8c3e33fbc310000c0c00c7c0d
noncomputable def c564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c564t⟩
theorem c564t_closed : every (GhostNGram.checkLocal c564M c564S 1) c564t.values = true := by
  decide +kernel
noncomputable def c564 : VerifiedNonhalting4 := ⟨c564M,
  GhostNGram.check_neverHalts c564M c564S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c564t_closed)⟩
noncomputable def c565M : Machine 4 := unpackMachine4 2600535387
noncomputable def c565t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c8c3e33fbc310000c0c00c7c0d
noncomputable def c565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c565t⟩
theorem c565t_closed : every (GhostNGram.checkLocal c565M c565S 1) c565t.values = true := by
  decide +kernel
noncomputable def c565 : VerifiedNonhalting4 := ⟨c565M,
  GhostNGram.check_neverHalts c565M c565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c565t_closed)⟩
noncomputable def c566M : Machine 4 := unpackMachine4 3880535387
noncomputable def c566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc32f0cbc0d00cb03200c70310000c0cf033c31
noncomputable def c566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fcfe003f00f30fbc3ec3c8cf2f3c8cfe
noncomputable def c566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c566tl c566tr
noncomputable def c566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c566t⟩
theorem c566tl_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tl.values = true := by
  decide +kernel
theorem c566tr_closed : every (GhostNGram.checkLocal c566M c566S 1) c566tr.values = true := by
  decide +kernel
theorem c566t_closed : every (GhostNGram.checkLocal c566M c566S 1) c566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c566tl c566tr (by decide +kernel) c566tl_closed c566tr_closed
noncomputable def c566 : VerifiedNonhalting4 := ⟨c566M,
  GhostNGram.check_neverHalts c566M c566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c566t_closed)⟩
noncomputable def c567M : Machine 4 := unpackMachine4 7720535387
noncomputable def c567t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c8c3e33fbc310000c0c00c7c0d
noncomputable def c567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c567t⟩
theorem c567t_closed : every (GhostNGram.checkLocal c567M c567S 1) c567t.values = true := by
  decide +kernel
noncomputable def c567 : VerifiedNonhalting4 := ⟨c567M,
  GhostNGram.check_neverHalts c567M c567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c567t_closed)⟩
noncomputable def c568M : Machine 4 := unpackMachine4 9000535387
noncomputable def c568t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf03c8c3e33fbc310000c0c00c7c0d
noncomputable def c568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c568t⟩
theorem c568t_closed : every (GhostNGram.checkLocal c568M c568S 1) c568t.values = true := by
  decide +kernel
noncomputable def c568 : VerifiedNonhalting4 := ⟨c568M,
  GhostNGram.check_neverHalts c568M c568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c568t_closed)⟩
noncomputable def c569M : Machine 4 := unpackMachine4 10280535387
noncomputable def c569t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fe0003c00f23c0cbf0320c0f8f00d000c8003100000300c3c0c43032
noncomputable def c569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 4 3 2 0xfcf0c0), c569t⟩
theorem c569t_closed : every (GhostNGram.checkLocal c569M c569S 2) c569t.values = true := by
  decide +kernel
noncomputable def c569 : VerifiedNonhalting4 := ⟨c569M,
  GhostNGram.check_neverHalts c569M c569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c569t_closed)⟩
noncomputable def c570M : Machine 4 := unpackMachine4 14120535387
noncomputable def c570t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe00ffc0d03c8c3e00c7c310000c00303000d
noncomputable def c570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c570t⟩
theorem c570t_closed : every (GhostNGram.checkLocal c570M c570S 1) c570t.values = true := by
  decide +kernel
noncomputable def c570 : VerifiedNonhalting4 := ⟨c570M,
  GhostNGram.check_neverHalts c570M c570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c570t_closed)⟩
noncomputable def c571M : Machine 4 := unpackMachine4 16680535387
noncomputable def c571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f33f80f230fbcfe30cbc31f037c0c0000c0c00c7c32
noncomputable def c571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c571t⟩
theorem c571t_closed : every (GhostNGram.checkLocal c571M c571S 1) c571t.values = true := by
  decide +kernel
noncomputable def c571 : VerifiedNonhalting4 := ⟨c571M,
  GhostNGram.check_neverHalts c571M c571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c571t_closed)⟩
noncomputable def c572M : Machine 4 := unpackMachine4 20520535387
noncomputable def c572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf1f0c4331fcc4f0c00000c03030031
noncomputable def c572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfe3ff8c3efc37ccd03c8f3e
noncomputable def c572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c572tl c572tr
noncomputable def c572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c572t⟩
theorem c572tl_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tl.values = true := by
  decide +kernel
theorem c572tr_closed : every (GhostNGram.checkLocal c572M c572S 1) c572tr.values = true := by
  decide +kernel
theorem c572t_closed : every (GhostNGram.checkLocal c572M c572S 1) c572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c572tl c572tr (by decide +kernel) c572tl_closed c572tr_closed
noncomputable def c572 : VerifiedNonhalting4 := ⟨c572M,
  GhostNGram.check_neverHalts c572M c572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c572t_closed)⟩
noncomputable def c573M : Machine 4 := unpackMachine4 21800535387
noncomputable def c573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe00fc0f20fc8c3ef0c40f10000c0c00c7c0d
noncomputable def c573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c573t⟩
theorem c573t_closed : every (GhostNGram.checkLocal c573M c573S 1) c573t.values = true := by
  decide +kernel
noncomputable def c573 : VerifiedNonhalting4 := ⟨c573M,
  GhostNGram.check_neverHalts c573M c573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c573t_closed)⟩
noncomputable def c574M : Machine 4 := unpackMachine4 23080535387
noncomputable def c574t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03c8c3e33fbc310000c0c00c7c0d
noncomputable def c574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c574t⟩
theorem c574t_closed : every (GhostNGram.checkLocal c574M c574S 1) c574t.values = true := by
  decide +kernel
noncomputable def c574 : VerifiedNonhalting4 := ⟨c574M,
  GhostNGram.check_neverHalts c574M c574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c574t_closed)⟩
noncomputable def c575M : Machine 4 := unpackMachine4 2600535587
noncomputable def c575t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c0f230f8cfef0c400d0000c3c00c7c0d
noncomputable def c575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c575t⟩
theorem c575t_closed : every (GhostNGram.checkLocal c575M c575S 1) c575t.values = true := by
  decide +kernel
noncomputable def c575 : VerifiedNonhalting4 := ⟨c575M,
  GhostNGram.check_neverHalts c575M c575S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c575t_closed)⟩
noncomputable def c576M : Machine 4 := unpackMachine4 7720535587
noncomputable def c576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c7c31fcc4f3c000030030f0031
noncomputable def c576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccfe3ff8c3efc37ccd03c8f3e
noncomputable def c576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c576tl c576tr
noncomputable def c576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c576t⟩
theorem c576tl_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tl.values = true := by
  decide +kernel
theorem c576tr_closed : every (GhostNGram.checkLocal c576M c576S 1) c576tr.values = true := by
  decide +kernel
theorem c576t_closed : every (GhostNGram.checkLocal c576M c576S 1) c576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c576tl c576tr (by decide +kernel) c576tl_closed c576tr_closed
noncomputable def c576 : VerifiedNonhalting4 := ⟨c576M,
  GhostNGram.check_neverHalts c576M c576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c576t_closed)⟩
noncomputable def c577M : Machine 4 := unpackMachine4 9000535587
noncomputable def c577tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c4331fcc40310000c3c3cf3c31
noncomputable def c577tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33ccfe3ff8c3efc37ccd03c8f3e
noncomputable def c577t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c577tl c577tr
noncomputable def c577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c577t⟩
theorem c577tl_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tl.values = true := by
  decide +kernel
theorem c577tr_closed : every (GhostNGram.checkLocal c577M c577S 1) c577tr.values = true := by
  decide +kernel
theorem c577t_closed : every (GhostNGram.checkLocal c577M c577S 1) c577t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c577tl c577tr (by decide +kernel) c577tl_closed c577tr_closed
noncomputable def c577 : VerifiedNonhalting4 := ⟨c577M,
  GhostNGram.check_neverHalts c577M c577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c577t_closed)⟩
noncomputable def c578M : Machine 4 := unpackMachine4 14120535587
noncomputable def c578t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c8c3e33fbc310000c3c00c7c0d
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c578t⟩
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  decide +kernel
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 16680535587
noncomputable def c579t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff03c8c3e33fbc310000c3c00c7c0d
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  decide +kernel
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 20520535587
noncomputable def c580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4331fcc7cf13cf003100003c030f3c31
noncomputable def c580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cf8cfe3ff80f2fc37ccdff34c3e
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c580t⟩
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tl.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 1) c580tr.values = true := by
  decide +kernel
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 1) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 21800535587
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037cf10fc7ff100c7c310000c3c3cf3f31
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cf8cfe3ff83f2f337fcd03c8c3e
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 23080535587
noncomputable def c582t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f230f8cfef0c7c0d0000c3c00c40f2
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  decide +kernel
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 5544559207
noncomputable def c583t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc00cc0f30f8cfe000c00df0340310000c00f0c40f2
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c583t⟩
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  decide +kernel
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 6184559207
noncomputable def c584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30dfc37ff1fcc7cf1f034031f0c4cc000000c03f00331
noncomputable def c584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f3c3f0f3c0cf333cfcccfe3ff8c3eff340f23cf8033
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c584t⟩
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tl.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 1) c584tr.values = true := by
  decide +kernel
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 1) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 7720559227
noncomputable def c585t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c8c3e33fbc31000000c00c7c0d
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  decide +kernel
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 7720559247
noncomputable def c586t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c8c3e33fbc31000000c00c7c0d
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  decide +kernel
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 7720559267
noncomputable def c587tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x32c0cb031f0c7c0d3033c0c000000cc030031
noncomputable def c587tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03fc3e33fbcfe33cbcf2f0c80f2c3c8c3e
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c587t⟩
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tl.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 1) c587tr.values = true := by
  decide +kernel
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 1) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 7720559327
noncomputable def c588t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c8c3e33fbc31000000c00c7c0d
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c588t⟩
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 1) c588t.values = true := by
  decide +kernel
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 7720559347
noncomputable def c589t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c8c3e33fbc31000000c00c7c0d
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c589t⟩
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 1) c589t.values = true := by
  decide +kernel
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
noncomputable def c590M : Machine 4 := unpackMachine4 7720559367
noncomputable def c590tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3230cbc313037c0df030031000000c3030c31
noncomputable def c590tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fcfe003cc0ff0f80fe03c803e30f8cfe
noncomputable def c590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c590tl c590tr
noncomputable def c590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c590t⟩
theorem c590tl_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tl.values = true := by
  decide +kernel
theorem c590tr_closed : every (GhostNGram.checkLocal c590M c590S 1) c590tr.values = true := by
  decide +kernel
theorem c590t_closed : every (GhostNGram.checkLocal c590M c590S 1) c590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c590tl c590tr (by decide +kernel) c590tl_closed c590tr_closed
noncomputable def c590 : VerifiedNonhalting4 := ⟨c590M,
  GhostNGram.check_neverHalts c590M c590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c590t_closed)⟩
noncomputable def c591M : Machine 4 := unpackMachine4 7720559447
noncomputable def c591t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf303c0fe03c8c3e33fbc313034031000003c30c7c0d
noncomputable def c591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c591t⟩
theorem c591t_closed : every (GhostNGram.checkLocal c591M c591S 1) c591t.values = true := by
  decide +kernel
noncomputable def c591 : VerifiedNonhalting4 := ⟨c591M,
  GhostNGram.check_neverHalts c591M c591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c591t_closed)⟩
noncomputable def c592M : Machine 4 := unpackMachine4 7720559467
noncomputable def c592t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff3f8c0f30fbc3203c8cfef034031f0c4c3c000003cf0f0c32
noncomputable def c592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c592t⟩
theorem c592t_closed : every (GhostNGram.checkLocal c592M c592S 1) c592t.values = true := by
  decide +kernel
noncomputable def c592 : VerifiedNonhalting4 := ⟨c592M,
  GhostNGram.check_neverHalts c592M c592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c592t_closed)⟩
noncomputable def c593M : Machine 4 := unpackMachine4 7720559527
noncomputable def c593tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d0cc7f31f3c403100000c000f3c31
noncomputable def c593tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3cffe303cf3ef3340f230f8cfe
noncomputable def c593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c593tl c593tr
noncomputable def c593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c593t⟩
theorem c593tl_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tl.values = true := by
  decide +kernel
theorem c593tr_closed : every (GhostNGram.checkLocal c593M c593S 1) c593tr.values = true := by
  decide +kernel
theorem c593t_closed : every (GhostNGram.checkLocal c593M c593S 1) c593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c593tl c593tr (by decide +kernel) c593tl_closed c593tr_closed
noncomputable def c593 : VerifiedNonhalting4 := ⟨c593M,
  GhostNGram.check_neverHalts c593M c593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c593t_closed)⟩
noncomputable def c594M : Machine 4 := unpackMachine4 7720559547
noncomputable def c594t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe303c0f20fc8c3ef0c40f1000003c00c7c0d
noncomputable def c594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c594t⟩
theorem c594t_closed : every (GhostNGram.checkLocal c594M c594S 1) c594t.values = true := by
  decide +kernel
noncomputable def c594 : VerifiedNonhalting4 := ⟨c594M,
  GhostNGram.check_neverHalts c594M c594S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c594t_closed)⟩
noncomputable def c595M : Machine 4 := unpackMachine4 7720559567
noncomputable def c595t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03c8c3e33fbc31000003c00c7c0d
noncomputable def c595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c595t⟩
theorem c595t_closed : every (GhostNGram.checkLocal c595M c595S 1) c595t.values = true := by
  decide +kernel
noncomputable def c595 : VerifiedNonhalting4 := ⟨c595M,
  GhostNGram.check_neverHalts c595M c595S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c595t_closed)⟩
noncomputable def c596M : Machine 4 := unpackMachine4 9384559207
noncomputable def c596t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3e33f80030037c0d0000031f0c40f2
noncomputable def c596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c596t⟩
theorem c596t_closed : every (GhostNGram.checkLocal c596M c596S 1) c596t.values = true := by
  decide +kernel
noncomputable def c596 : VerifiedNonhalting4 := ⟨c596M,
  GhostNGram.check_neverHalts c596M c596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c596t_closed)⟩
noncomputable def c597M : Machine 4 := unpackMachine4 10024559207
noncomputable def c597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0dfcc7cf10037c3100000c000c4331
noncomputable def c597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f3ff8033303cf3ef3340f230f8cfe
noncomputable def c597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c597tl c597tr
noncomputable def c597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c597t⟩
theorem c597tl_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tl.values = true := by
  decide +kernel
theorem c597tr_closed : every (GhostNGram.checkLocal c597M c597S 1) c597tr.values = true := by
  decide +kernel
theorem c597t_closed : every (GhostNGram.checkLocal c597M c597S 1) c597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c597tl c597tr (by decide +kernel) c597tl_closed c597tr_closed
noncomputable def c597 : VerifiedNonhalting4 := ⟨c597M,
  GhostNGram.check_neverHalts c597M c597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c597t_closed)⟩
noncomputable def c598M : Machine 4 := unpackMachine4 11944559207
noncomputable def c598t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303ccfe000c00ff0340f20000031f0c4c3e
noncomputable def c598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c598t⟩
theorem c598t_closed : every (GhostNGram.checkLocal c598M c598S 1) c598t.values = true := by
  decide +kernel
noncomputable def c598 : VerifiedNonhalting4 := ⟨c598M,
  GhostNGram.check_neverHalts c598M c598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c598t_closed)⟩
noncomputable def c599M : Machine 4 := unpackMachine4 12584559207
noncomputable def c599tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0dfcc7cf1f037c3100000c000c4331
noncomputable def c599tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0f00cc00f303ccfe03c8c3e3cf8ffe
noncomputable def c599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c599tl c599tr
noncomputable def c599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c599t⟩
theorem c599tl_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tl.values = true := by
  decide +kernel
theorem c599tr_closed : every (GhostNGram.checkLocal c599M c599S 1) c599tr.values = true := by
  decide +kernel
theorem c599t_closed : every (GhostNGram.checkLocal c599M c599S 1) c599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c599tl c599tr (by decide +kernel) c599tl_closed c599tr_closed
noncomputable def c599 : VerifiedNonhalting4 := ⟨c599M,
  GhostNGram.check_neverHalts c599M c599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c599t_closed)⟩
noncomputable def c600M : Machine 4 := unpackMachine4 14504559207
noncomputable def c600t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcc3f33f80f230f80033037c310037c000000c0000c7c0d
noncomputable def c600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c600t⟩
theorem c600t_closed : every (GhostNGram.checkLocal c600M c600S 1) c600t.values = true := by
  decide +kernel
noncomputable def c600 : VerifiedNonhalting4 := ⟨c600M,
  GhostNGram.check_neverHalts c600M c600S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c600t_closed)⟩
noncomputable def c601M : Machine 4 := unpackMachine4 15144559207
noncomputable def c601tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf1003433100c7c31fcc7f000303c000000c003c03cc0
noncomputable def c601tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3f3cfc03333f8ffe00fc0f230fbf0df034f0df334f3e
noncomputable def c601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c601tl c601tr
noncomputable def c601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c601t⟩
theorem c601tl_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tl.values = true := by
  decide +kernel
theorem c601tr_closed : every (GhostNGram.checkLocal c601M c601S 1) c601tr.values = true := by
  decide +kernel
theorem c601t_closed : every (GhostNGram.checkLocal c601M c601S 1) c601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c601tl c601tr (by decide +kernel) c601tl_closed c601tr_closed
noncomputable def c601 : VerifiedNonhalting4 := ⟨c601M,
  GhostNGram.check_neverHalts c601M c601S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c601t_closed)⟩
noncomputable def c602M : Machine 4 := unpackMachine4 15336559207
noncomputable def c602t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc3f300fc03330f8cfe03cfc0d0034c0d00c40003003c00f0c40f2
noncomputable def c602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c602t⟩
theorem c602t_closed : every (GhostNGram.checkLocal c602M c602S 1) c602t.values = true := by
  decide +kernel
noncomputable def c602 : VerifiedNonhalting4 := ⟨c602M,
  GhostNGram.check_neverHalts c602M c602S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c602t_closed)⟩
noncomputable def c603M : Machine 4 := unpackMachine4 20520559227
noncomputable def c603t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0f230f8cfe00c7c31000000c0333c0d
noncomputable def c603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c603t⟩
theorem c603t_closed : every (GhostNGram.checkLocal c603M c603S 1) c603t.values = true := by
  decide +kernel
noncomputable def c603 : VerifiedNonhalting4 := ⟨c603M,
  GhostNGram.check_neverHalts c603M c603S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c603t_closed)⟩
noncomputable def c604M : Machine 4 := unpackMachine4 20520559267
noncomputable def c604tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f0df034f0df3c7f3133c4c0d0cc4c31f0c40cc00000c000c4f31
noncomputable def c604tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcfcf3f00fc3fe3ff8c3f03f833e3cf803ef3340f230f8cfe
noncomputable def c604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c604tl c604tr
noncomputable def c604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c604t⟩
theorem c604tl_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tl.values = true := by
  decide +kernel
theorem c604tr_closed : every (GhostNGram.checkLocal c604M c604S 1) c604tr.values = true := by
  decide +kernel
theorem c604t_closed : every (GhostNGram.checkLocal c604M c604S 1) c604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c604tl c604tr (by decide +kernel) c604tl_closed c604tr_closed
noncomputable def c604 : VerifiedNonhalting4 := ⟨c604M,
  GhostNGram.check_neverHalts c604M c604S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c604t_closed)⟩
noncomputable def c605M : Machine 4 := unpackMachine4 20520559287
noncomputable def c605tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37f31f3c7c0d00c7c3100000c00330331
noncomputable def c605tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f00fcc3f0cfccfe03c8c3e3cf8ffe
noncomputable def c605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c605tl c605tr
noncomputable def c605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c605t⟩
theorem c605tl_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tl.values = true := by
  decide +kernel
theorem c605tr_closed : every (GhostNGram.checkLocal c605M c605S 1) c605tr.values = true := by
  decide +kernel
theorem c605t_closed : every (GhostNGram.checkLocal c605M c605S 1) c605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c605tl c605tr (by decide +kernel) c605tl_closed c605tr_closed
noncomputable def c605 : VerifiedNonhalting4 := ⟨c605M,
  GhostNGram.check_neverHalts c605M c605S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c605t_closed)⟩
noncomputable def c606M : Machine 4 := unpackMachine4 20520559327
noncomputable def c606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037f31f3c403100003000333c31
noncomputable def c606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcffe30fcf3ef3340f230f8cfe
noncomputable def c606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c606tl c606tr
noncomputable def c606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c606t⟩
theorem c606tl_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tl.values = true := by
  decide +kernel
theorem c606tr_closed : every (GhostNGram.checkLocal c606M c606S 1) c606tr.values = true := by
  decide +kernel
theorem c606t_closed : every (GhostNGram.checkLocal c606M c606S 1) c606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c606tl c606tr (by decide +kernel) c606tl_closed c606tr_closed
noncomputable def c606 : VerifiedNonhalting4 := ⟨c606M,
  GhostNGram.check_neverHalts c606M c606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c606t_closed)⟩
noncomputable def c607M : Machine 4 := unpackMachine4 20520559347
noncomputable def c607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf037f31f3c7c3100000cc00c4331
noncomputable def c607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfcffe30fcf3ef3340f230f8cfe
noncomputable def c607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c607tl c607tr
noncomputable def c607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c607t⟩
theorem c607tl_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tl.values = true := by
  decide +kernel
theorem c607tr_closed : every (GhostNGram.checkLocal c607M c607S 1) c607tr.values = true := by
  decide +kernel
theorem c607t_closed : every (GhostNGram.checkLocal c607M c607S 1) c607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c607tl c607tr (by decide +kernel) c607tl_closed c607tr_closed
noncomputable def c607 : VerifiedNonhalting4 := ⟨c607M,
  GhostNGram.check_neverHalts c607M c607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c607t_closed)⟩
noncomputable def c608M : Machine 4 := unpackMachine4 20520559367
noncomputable def c608tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc8ccdf337c0d33c7cf1fc3433100c7c31333000003000ccf333f31
noncomputable def c608tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfcc3f3ffbffef0ffcfefcf8cfe0cf8cf230fbc3e3cf83fe
noncomputable def c608t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c608tl c608tr
noncomputable def c608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c608t⟩
theorem c608tl_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tl.values = true := by
  decide +kernel
theorem c608tr_closed : every (GhostNGram.checkLocal c608M c608S 1) c608tr.values = true := by
  decide +kernel
theorem c608t_closed : every (GhostNGram.checkLocal c608M c608S 1) c608t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c608tl c608tr (by decide +kernel) c608tl_closed c608tr_closed
noncomputable def c608 : VerifiedNonhalting4 := ⟨c608M,
  GhostNGram.check_neverHalts c608M c608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c608t_closed)⟩
noncomputable def c609M : Machine 4 := unpackMachine4 20520559427
noncomputable def c609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f31f3c7c3103f00310cc7cc030f3f000003c000300f3c
noncomputable def c609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fcf3f33f8ffe00fc0f230fbf0df034f0df334f3e
noncomputable def c609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c609tl c609tr
noncomputable def c609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c609t⟩
theorem c609tl_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tl.values = true := by
  decide +kernel
theorem c609tr_closed : every (GhostNGram.checkLocal c609M c609S 1) c609tr.values = true := by
  decide +kernel
theorem c609t_closed : every (GhostNGram.checkLocal c609M c609S 1) c609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c609tl c609tr (by decide +kernel) c609tl_closed c609tr_closed
noncomputable def c609 : VerifiedNonhalting4 := ⟨c609M,
  GhostNGram.check_neverHalts c609M c609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c609t_closed)⟩
noncomputable def c610M : Machine 4 := unpackMachine4 20520559447
noncomputable def c610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037f31f3c4c0d00c7c3100000c003f0331
noncomputable def c610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3cfcffe00fcc3f30f8f3efc37ccd03c8cfe
noncomputable def c610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c610tl c610tr
noncomputable def c610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c610t⟩
theorem c610tl_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tl.values = true := by
  decide +kernel
theorem c610tr_closed : every (GhostNGram.checkLocal c610M c610S 1) c610tr.values = true := by
  decide +kernel
theorem c610t_closed : every (GhostNGram.checkLocal c610M c610S 1) c610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c610tl c610tr (by decide +kernel) c610tl_closed c610tr_closed
noncomputable def c610 : VerifiedNonhalting4 := ⟨c610M,
  GhostNGram.check_neverHalts c610M c610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c610t_closed)⟩
noncomputable def c611M : Machine 4 := unpackMachine4 20520559467
noncomputable def c611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8c3e33fbc3100000fc00c7c0d
noncomputable def c611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c611t⟩
theorem c611t_closed : every (GhostNGram.checkLocal c611M c611S 1) c611t.values = true := by
  decide +kernel
noncomputable def c611 : VerifiedNonhalting4 := ⟨c611M,
  GhostNGram.check_neverHalts c611M c611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c611t_closed)⟩
noncomputable def c612M : Machine 4 := unpackMachine4 20520559487
noncomputable def c612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3f03c8c3e33fbc3100000fc00c7c0d
noncomputable def c612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c612t⟩
theorem c612t_closed : every (GhostNGram.checkLocal c612M c612S 1) c612t.values = true := by
  decide +kernel
noncomputable def c612 : VerifiedNonhalting4 := ⟨c612M,
  GhostNGram.check_neverHalts c612M c612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c612t_closed)⟩
noncomputable def c613M : Machine 4 := unpackMachine4 20520559527
noncomputable def c613tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037f31f3c7ff100c7c3100003c003f0331
noncomputable def c613tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f33f8ffe30fcc3ef337fcd03c8f3e
noncomputable def c613t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c613tl c613tr
noncomputable def c613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c613t⟩
theorem c613tl_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tl.values = true := by
  decide +kernel
theorem c613tr_closed : every (GhostNGram.checkLocal c613M c613S 1) c613tr.values = true := by
  decide +kernel
theorem c613t_closed : every (GhostNGram.checkLocal c613M c613S 1) c613t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c613tl c613tr (by decide +kernel) c613tl_closed c613tr_closed
noncomputable def c613 : VerifiedNonhalting4 := ⟨c613M,
  GhostNGram.check_neverHalts c613M c613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c613t_closed)⟩
noncomputable def c614M : Machine 4 := unpackMachine4 20520559547
noncomputable def c614tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc343f1ffc7c0df0c7f3100000fc00c7cf1
noncomputable def c614tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f33f8ffe30fcc3eff340f20fc8f3e
noncomputable def c614t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c614tl c614tr
noncomputable def c614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c614t⟩
theorem c614tl_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tl.values = true := by
  decide +kernel
theorem c614tr_closed : every (GhostNGram.checkLocal c614M c614S 1) c614tr.values = true := by
  decide +kernel
theorem c614t_closed : every (GhostNGram.checkLocal c614M c614S 1) c614t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c614tl c614tr (by decide +kernel) c614tl_closed c614tr_closed
noncomputable def c614 : VerifiedNonhalting4 := ⟨c614M,
  GhostNGram.check_neverHalts c614M c614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c614t_closed)⟩
noncomputable def c615M : Machine 4 := unpackMachine4 20520559567
noncomputable def c615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3f230f8cfef0c7c0d00000fc00c40f2
noncomputable def c615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c615t⟩
theorem c615t_closed : every (GhostNGram.checkLocal c615M c615S 1) c615t.values = true := by
  decide +kernel
noncomputable def c615 : VerifiedNonhalting4 := ⟨c615M,
  GhostNGram.check_neverHalts c615M c615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c615t_closed)⟩
noncomputable def c616M : Machine 4 := unpackMachine4 22184559207
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x337c0dfc37f310000031f0c7cf1
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfc30330fccfe03c8c3e3cf8ffe
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 1) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 1) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 22824559207
noncomputable def c617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0dfcc7cf1f037c3100000c000c4331
noncomputable def c617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f3ff833330fcf3ef3340f230f8cfe
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c617t⟩
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  decide +kernel
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 24744559207
noncomputable def c618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf337ff1f037f0df0c7f31000030000c7cf1
noncomputable def c618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f0cc3f3cfccfe03c8c3e3cf8ffe
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c618t⟩
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  decide +kernel
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 25384559207
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc37cf1ffc7c0df0c433100003c000c7f31
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f330fcf3f3cf8cfeff340f230f8ffe
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 1) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 1) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 1064599327
noncomputable def c620tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc3d3fcc4f03d3f0c400313c0c4f3313cf30f0cc3f330330c000000c0c0fc30ffcc
noncomputable def c620tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfcffff3fc3cff333ffccffcf3fc0cc30fe0f3f8303e3fcf400f20f0fbfc33
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c620t⟩
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tl.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 2) c620tr.values = true := by
  decide +kernel
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 2) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 1320615387
noncomputable def c621tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c7c310cc7f313330fcc00000c00f00031
noncomputable def c621tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3cf3e33f8ffefff40f2f0f7f3df3f4c3e
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c621t⟩
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  decide +kernel
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 2600615387
noncomputable def c622t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe0c3c0f20fc8c3ef0c40f10000ccc00c7c3d
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c622t⟩
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 1) c622t.values = true := by
  decide +kernel
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 3880615387
noncomputable def c623t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f03c8c3e33fbc310000ccc00c7c3d
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c623t⟩
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 1) c623t.values = true := by
  decide +kernel
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 7720615387
noncomputable def c624tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dfcc7cf1ffc40310000ccc3f33c31
noncomputable def c624tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccfe3ff8c3ef3f7ffd03c8f3e
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c624t⟩
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tl.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 1) c624tr.values = true := by
  decide +kernel
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 1) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 9000615387
noncomputable def c625tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dfcc7cf1ffc40310000ccc3f33c31
noncomputable def c625tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ccfe3ff8c3ef3f7ffd03c8f3e
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c625t⟩
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tl.values = true := by
  decide +kernel
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 1) c625tr.values = true := by
  decide +kernel
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 1) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 10280615387
noncomputable def c626tllll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x784d4da4da540001c000f69d0784d6934da541e134f4d36950784d4d34da541e134f6936950784d4cf4da541e135a3d36950784d00f4da540000000000800784d0004da541e134f3d36950784d0134da54
noncomputable def c626tlllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x8501007440000242400074da3da741e135a4cf69d000073da3da7484d5400001404784d0133da741e134f4cf69d0784d4cf3da741e13403cf69d0784d3cf3da741e135a3cf69d0784d4d33da74
noncomputable def c626tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132272108067444) c626tllll c626tlllr
noncomputable def c626tllrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2135d4da3cf2d84d7400133cb6135d6933cf2d84d74f4cf3cb6135d4d33cf2d84d74f68f3cb6135d4cf3cf2d84d75a3cf3cb6135d00f3cf2d0077400003c96135d0003cf2d84d74f3cf3cb6135d0133cf2d
noncomputable def c626tllrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2135500f3d33d84d54f3cf4cf613550000133d84d74f6933cb6135d4da4cf2d84d54000f4cf6135d3d34cf2d84d7534d33cb6135d68f4cf2d84d74f3d33cb6135d4cf4cf2d84d7404d33cb6135d6934cf2d
noncomputable def c626tllr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584240122351405) c626tllrl c626tllrr
noncomputable def c626tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584240106311445) c626tlll c626tllr
noncomputable def c626tlrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2135568f4d33d84d5404d34cf613553cf4d33d84d5400134cf6135500f4d33d84d5533d34cf613556933d33d84d54f68f4cf613553d33d33d84d55a3cf4cf613550133d33d84d5534cf4cf613554da3d33d
noncomputable def c626tlrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x213556936933d84d5400004d3613553d36933d84d55a3da4cf613550136933d84d5534da4cf6135500f6933d84d54f3da4cf613553da4d33d84d5534d34cf613556934d33d84d5536934cf613554cf6933d
noncomputable def c626tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584206773441341) c626tlrll c626tlrlr
noncomputable def c626tlrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x2135500f4d34d84d54f3d34d3613554da3d34d84d55a4cf4d3613553da3d34d84d5400134d3613550133d34d84d54f4cf4d3613554cf3d34d84d5403cf4d3613553cf3d34d84d55a3cf4d3613554d33d34d
noncomputable def c626tlrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x213550136934d84d54f4da4d3613554cf6934d84d5403da4d3613553cf6934d84d55a3da4d3613556934d34d84d54f6934d3613553d34d34d84d55a3d34d3613550134d34d84d5534d34d3613554da4d34d
noncomputable def c626tlrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584207037682509) c626tlrrl c626tlrrr
noncomputable def c626tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584205746819917) c626tlrl c626tlrr
noncomputable def c626tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584207037616957) c626tll c626tlr
noncomputable def c626trlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x213553cf3cb6984d5533cf2da613550003cb690075d34da7d8401d769369f6184d5403cf2da401d768f69f610075c04da7d8401d73cf69f6184d55a4da4d3401d700f69f610075d33da7d8401d73d369f61
noncomputable def c626trllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x213550134cb6984d54f4d32da613554cf4cb6984d5403d32da613553cf4cb6984d55a3d32da613553da3cb6984d55368f2da613554d33cb6984d5404cf2da613553d33cb6984d55a4cf2da613550004cb69
noncomputable def c626trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584207507377001) c626trlll c626trllr
noncomputable def c626trlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x21470200000f6981c0801dd4d368f7d0077404da3df401dd3d368f7d00775a4da3df401dd3cf68f7d0077533da3df613554da4cb6984d55a4d32da613553da4cb690077403da3df401dd68f68f7d
noncomputable def c626trlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x784d4da3d53e1e134001354f8784d6933d53e1e134f4cf54f8784d4d33d53e1e134f68f54f8784d4cf3d53e1e135a3cf54f8784d00f3d53e1e134000054f8784d0003d53e1e134f3cf54f8784d0133d53e
noncomputable def c626trlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 30064808214) c626trlrl c626trlrr
noncomputable def c626trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584207041874793) c626trll c626trlr
noncomputable def c626trrll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x784d4cf6953e1e135a3da54f8784d00f6953e1e134f69354f8784d4da4d53e1e134f3da54f8784d3d34d53e1e13534d354f8784d68f4d53e1e134f3d354f8784d4cf4d53e1e13404d354f8784d6934d53e
noncomputable def c626trrlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x784d4d32dd561e135a4cb7558784d0132dd561e13533cb7558784d68f2dd561e134f4cb7558784d00015d561e13403cb7558784d6936953e1e134f4da54f8784d4d36953e0001c00097518784d3cf2dd56
noncomputable def c626trrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132272128169278) c626trrll c626trrlr
noncomputable def c626trrrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1e13d33cd6a0078534cf35a801e168f3cd6a00784f3cf35a801e14cf3cd6a0078404cf35a8000768f6a16200784000f35a800073cf6a1620001d369f7578000700f6a1620001d33da858801e100f3cd6a
noncomputable def c626trrrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0x1e14d36983700785a4da60dc01e10136983700784f3da60dc01e14cf6983700784f4da60dc000000f6981f00001a3da607c00073da6178600784f68f35a801e14da3cd6a0001d36985e1801e100f69837
noncomputable def c626trrr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2067644271978) c626trrrl c626trrrr
noncomputable def c626trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31099182430) c626trrl c626trrr
noncomputable def c626tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132272123860286) c626trl c626trr
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 584207041991501) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 32 3 6 0x6936934da3d36804da68f6933da3cf6803da4da4cf6936934d34d33d34c04d368f4d33d33cf4c03d30004d368f3da3da4cf4d33cf4cf0133da3cf4cf3cf3cf00f3c000f000080000), (unpackWindows 4 3 6 0x784784d0001c0000), c626t⟩
theorem c626tllll_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tllll.values = true := by
  decide +kernel
theorem c626tlllr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tlllr.values = true := by
  decide +kernel
theorem c626tlll_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132272108067444) c626tllll c626tlllr (by decide +kernel) c626tllll_closed c626tlllr_closed
theorem c626tllrl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tllrl.values = true := by
  decide +kernel
theorem c626tllrr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tllrr.values = true := by
  decide +kernel
theorem c626tllr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tllr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584240122351405) c626tllrl c626tllrr (by decide +kernel) c626tllrl_closed c626tllrr_closed
theorem c626tll_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584240106311445) c626tlll c626tllr (by decide +kernel) c626tlll_closed c626tllr_closed
theorem c626tlrll_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tlrll.values = true := by
  decide +kernel
theorem c626tlrlr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tlrlr.values = true := by
  decide +kernel
theorem c626tlrl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584206773441341) c626tlrll c626tlrlr (by decide +kernel) c626tlrll_closed c626tlrlr_closed
theorem c626tlrrl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tlrrl.values = true := by
  decide +kernel
theorem c626tlrrr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tlrrr.values = true := by
  decide +kernel
theorem c626tlrr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tlrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584207037682509) c626tlrrl c626tlrrr (by decide +kernel) c626tlrrl_closed c626tlrrr_closed
theorem c626tlr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584205746819917) c626tlrl c626tlrr (by decide +kernel) c626tlrl_closed c626tlrr_closed
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584207037616957) c626tll c626tlr (by decide +kernel) c626tll_closed c626tlr_closed
theorem c626trlll_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trlll.values = true := by
  decide +kernel
theorem c626trllr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trllr.values = true := by
  decide +kernel
theorem c626trll_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584207507377001) c626trlll c626trllr (by decide +kernel) c626trlll_closed c626trllr_closed
theorem c626trlrl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trlrl.values = true := by
  decide +kernel
theorem c626trlrr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trlrr.values = true := by
  decide +kernel
theorem c626trlr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 30064808214) c626trlrl c626trlrr (by decide +kernel) c626trlrl_closed c626trlrr_closed
theorem c626trl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584207041874793) c626trll c626trlr (by decide +kernel) c626trll_closed c626trlr_closed
theorem c626trrll_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trrll.values = true := by
  decide +kernel
theorem c626trrlr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trrlr.values = true := by
  decide +kernel
theorem c626trrl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132272128169278) c626trrll c626trrlr (by decide +kernel) c626trrll_closed c626trrlr_closed
theorem c626trrrl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trrrl.values = true := by
  decide +kernel
theorem c626trrrr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trrrr.values = true := by
  decide +kernel
theorem c626trrr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trrr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2067644271978) c626trrrl c626trrrr (by decide +kernel) c626trrrl_closed c626trrrr_closed
theorem c626trr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31099182430) c626trrl c626trrr (by decide +kernel) c626trrl_closed c626trrr_closed
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132272123860286) c626trl c626trr (by decide +kernel) c626trl_closed c626trr_closed
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 2) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 584207041991501) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 14120615387
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f31f3c4031f0c43313f00ccc00000c03300fcc
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0cfcc3e3cf8cfef3f7ffdf0f433dfcf40f2
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 1) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 1) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 16680615387
noncomputable def c628t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfc33f3cfccfe30fbc3ef3f8cf2f0f40f200c40003333cccf0c7cf2
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c628t⟩
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 1) c628t.values = true := by
  decide +kernel
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 20520615387
noncomputable def c629tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4331fcc7cf13f3003100000c03333c31
noncomputable def c629tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf8cfe3ff80f2fcf7cfdfff4c3e
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c629t⟩
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tl.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 1) c629tr.values = true := by
  decide +kernel
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 1) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 21800615387
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f1f3c7ff100c7c310000ccc3f33f31
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3cf8cfe3ff83f2f3f7ffd03c8c3e
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 1) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 1) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 23080615387
noncomputable def c631tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3dfcc7cf1ffc40310000ccc3f33c31
noncomputable def c631tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfccfe3ff8c3ef3f7ffd03c8f3e
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c631t⟩
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tl.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 1) c631tr.values = true := by
  decide +kernel
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 1) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 14120615487
noncomputable def c632t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c3f30fbc3d03c8cfef0c7cfc00c40fc0003c0033f0c3d
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c632t⟩
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  decide +kernel
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 2600615587
noncomputable def c633tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff1f0f4331fcc7cf13ff003100003c033f3c31
noncomputable def c633tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf3e33f8ffefff40f203f7cfd0ff4c3e
noncomputable def c633t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c633tl c633tr
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c633t⟩
theorem c633tl_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tl.values = true := by
  decide +kernel
theorem c633tr_closed : every (GhostNGram.checkLocal c633M c633S 1) c633tr.values = true := by
  decide +kernel
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c633tl c633tr (by decide +kernel) c633tl_closed c633tr_closed
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 7720615587
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff1f0c7f31f3c4ffc000030033f0031
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3cf8cfe3ff80f2fcf7cfdfff4c3e
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 9000615587
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10cc7f31f3c40310000cfc3ff3c31
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3cf8cfe3ff80f2fcf7cfdfff4c3e
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 14120615587
noncomputable def c636t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03c8c3e33fbc310000cfc00c7c3d
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c636t⟩
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  decide +kernel
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 16680615587
noncomputable def c637t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff03c8c3e33fbc310000cfc00c7c3d
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c637t⟩
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 1) c637t.values = true := by
  decide +kernel
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 20520615587
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4331fcc7cf13ff003100003c033f3c31
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3cf8cfe3ff80f2fcf7cfdfff4c3e
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 21800615587
noncomputable def c639t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff33f8ffe0fcbffd03c8c3ef0f7c310fc4ffc0000cfc00c7cfd
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c639t⟩
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  decide +kernel
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 23080615587
noncomputable def c640t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83ff30f80f20fc8cfef3f7c31f0f4ffc0000cfc00c7ffd
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c640t⟩
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  decide +kernel
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 5544639207
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf2f0f40f2c3c8c31f0c40310003000c0c4c3d
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccfc03c0cfc33fcfe000f0fef0f80fe33f800f
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 6184639207
noncomputable def c642tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc7f31f0c4331ccc73c000c70c000000c00f03031
noncomputable def c642tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3c8c3e03cb0f233cbf3df3f7c3dffc4c3d3cf7ffd
noncomputable def c642tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c642tll c642tlr
noncomputable def c642trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cc3f3fff80330ccccfef3f80fe3cfbf3ec3f8ffe
noncomputable def c642trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3fccf0f3f3cf033f0cfc03c30fcc3cccf
noncomputable def c642tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c642trl c642trr
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c642t⟩
theorem c642tll_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tll.values = true := by
  decide +kernel
theorem c642tlr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tlr.values = true := by
  decide +kernel
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c642tll c642tlr (by decide +kernel) c642tll_closed c642tlr_closed
theorem c642trl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642trl.values = true := by
  decide +kernel
theorem c642trr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642trr.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c642trl c642trr (by decide +kernel) c642trl_closed c642trr_closed
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 7720639227
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc4331fcc7cf10c3003100000c00f03c31
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3ccfe3ff8ccf03c8c3efcf7cfdfff4f3e
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 7720639247
noncomputable def c644t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfe333c0f20fc8c3ef0c40f1000030c00c7c3d
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c644t⟩
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 1) c644t.values = true := by
  decide +kernel
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 7720639267
noncomputable def c645t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf03c8c3e33fbc31000030c00c7c3d
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c645t⟩
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  decide +kernel
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 7720639327
noncomputable def c646tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3df3c7ff1f0f7c31000030c00c7f31
noncomputable def c646tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cffe333cf3efff40f230f8cfe
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c646t⟩
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  decide +kernel
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 7720639347
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3df3c7ff1f0f7c31000030c00c7f31
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cffe333cf3efff40f230f8cfe
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 7720639367
noncomputable def c648tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc4c31f0c4f313c33f0c00003000c30031
noncomputable def c648tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32f3f7ffd00c8f3dffc4c3df0f7f3d
noncomputable def c648tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c648tll c648tlr
noncomputable def c648trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf8c3ef0f8f3ef3cbff23ccbf3203c803e
noncomputable def c648trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf333fccf3f3fffe33fbcfe3ff80cf
noncomputable def c648tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c648trl c648trr
noncomputable def c648t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c648tl c648tr
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c648t⟩
theorem c648tll_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tll.values = true := by
  decide +kernel
theorem c648tlr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tlr.values = true := by
  decide +kernel
theorem c648tl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c648tll c648tlr (by decide +kernel) c648tll_closed c648tlr_closed
theorem c648trl_closed : every (GhostNGram.checkLocal c648M c648S 1) c648trl.values = true := by
  decide +kernel
theorem c648trr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648trr.values = true := by
  decide +kernel
theorem c648tr_closed : every (GhostNGram.checkLocal c648M c648S 1) c648tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c648trl c648trr (by decide +kernel) c648trl_closed c648trr_closed
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c648tl c648tr (by decide +kernel) c648tl_closed c648tr_closed
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 7720639447
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f7f3df3c4ff1ffc7c31fcc433c000030000c4cf1
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3cfcf0ff8ffe333cc3e3cfbffdf3f4ffd03c8cfe
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 7720639467
noncomputable def c650t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fcfe333fc3ef3c8c3e33f80f2f0c7c3dfcf00000cf0f3c00c4cf2
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c650t⟩
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  decide +kernel
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 7720639527
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7f31f3c7ff100c7c3100000c00cf0331
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf33f8ffe333cc3ef3f7ffd03c8f3e
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 7720639547
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7cf1ffc7c3df0c7f31000033c00c40f1
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf33f8ffe333cc3efff40f20fc8f3e
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 7720639567
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3df3c7ff1f0f7c31000033c00c7f31
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cffe333cf3efff40f230f8cfe
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 9384639207
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf7ff1f0f433df0c7f31000030000c7cf1
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf3ff80c3333cf3efff40f230f8cfe
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 10024639207
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf7cf1ffc7c3df0c433100003c000c7f31
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3cffe03ccccf30f8f3ef3f7ffd03c8cfe
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part078
