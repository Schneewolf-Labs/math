import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c89M : Machine 4 := unpackMachine4 124743437
noncomputable def c89tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf0c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c89tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fe3ffbffe0fc8cfef0f4cfdf3f7cfe
noncomputable def c89t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c89tl c89tr
noncomputable def c89S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c89t⟩
theorem c89tl_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tl.values = true := by
  decide +kernel
theorem c89tr_closed : every (GhostNGram.checkLocal c89M c89S 1) c89tr.values = true := by
  decide +kernel
theorem c89t_closed : every (GhostNGram.checkLocal c89M c89S 1) c89t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c89tl c89tr (by decide +kernel) c89tl_closed c89tr_closed
noncomputable def c89 : VerifiedNonhalting4 := ⟨c89M,
  GhostNGram.check_neverHalts c89M c89S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c89t_closed)⟩
noncomputable def c90M : Machine 4 := unpackMachine4 70351437
noncomputable def c90tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4f0f1f03f030fc00ff3303c3c0f0f030000c3c030fc0c0c0fc
noncomputable def c90tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf380fc30cf3b33ce3cf3803f23c038f0fd0c3f730fdfc3f7f00e
noncomputable def c90t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258289) c90tl c90tr
noncomputable def c90S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c90t⟩
theorem c90tl_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tl.values = true := by
  decide +kernel
theorem c90tr_closed : every (GhostNGram.checkLocal c90M c90S 2) c90tr.values = true := by
  decide +kernel
theorem c90t_closed : every (GhostNGram.checkLocal c90M c90S 2) c90t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258289) c90tl c90tr (by decide +kernel) c90tl_closed c90tr_closed
noncomputable def c90 : VerifiedNonhalting4 := ⟨c90M,
  GhostNGram.check_neverHalts c90M c90S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c90t_closed)⟩
noncomputable def c91M : Machine 4 := unpackMachine4 92751437
noncomputable def c91tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc3ff00fc33f3cfc00f0c3c00c0c30f0c3c3c
noncomputable def c91tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc30f0c00e303bc0ef3f403203c40fd33f43f2
noncomputable def c91t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c91tl c91tr
noncomputable def c91S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c91t⟩
theorem c91tl_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tl.values = true := by
  decide +kernel
theorem c91tr_closed : every (GhostNGram.checkLocal c91M c91S 1) c91tr.values = true := by
  decide +kernel
theorem c91t_closed : every (GhostNGram.checkLocal c91M c91S 1) c91t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c91tl c91tr (by decide +kernel) c91tl_closed c91tr_closed
noncomputable def c91 : VerifiedNonhalting4 := ⟨c91M,
  GhostNGram.check_neverHalts c91M c91S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c91t_closed)⟩
noncomputable def c92M : Machine 4 := unpackMachine4 124751437
noncomputable def c92tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c92tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fe3ffbffef0f8cfe33f7cfd0fcbcfe
noncomputable def c92t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c92tl c92tr
noncomputable def c92S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c92t⟩
theorem c92tl_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tl.values = true := by
  decide +kernel
theorem c92tr_closed : every (GhostNGram.checkLocal c92M c92S 1) c92tr.values = true := by
  decide +kernel
theorem c92t_closed : every (GhostNGram.checkLocal c92M c92S 1) c92t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c92tl c92tr (by decide +kernel) c92tl_closed c92tr_closed
noncomputable def c92 : VerifiedNonhalting4 := ⟨c92M,
  GhostNGram.check_neverHalts c92M c92S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c92t_closed)⟩
noncomputable def c93M : Machine 4 := unpackMachine4 2627159437
noncomputable def c93tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031f00c703fc30ff3c3fc0c3f330fc000c3f0303c0f003fc
noncomputable def c93tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0f2fc3cbf0fd0c3cb30f2303f7c0fdc03c400fdc03f4f0fd
noncomputable def c93tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c93tll c93tlr
noncomputable def c93trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffc3fff0fcfc30ff0f3fc303f0f0fc3c0fc8c3f2f0fc8cfc3
noncomputable def c93trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3c33cfccf3cf3cfc0f3cc3cfcc03ff00f00f3fc3cf
noncomputable def c93tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12303) c93trl c93trr
noncomputable def c93t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c93tl c93tr
noncomputable def c93S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c93t⟩
theorem c93tll_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tll.values = true := by
  decide +kernel
theorem c93tlr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tlr.values = true := by
  decide +kernel
theorem c93tl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c93tll c93tlr (by decide +kernel) c93tll_closed c93tlr_closed
theorem c93trl_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trl.values = true := by
  decide +kernel
theorem c93trr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93trr.values = true := by
  decide +kernel
theorem c93tr_closed : every (GhostNGram.checkLocal c93M c93S 2) c93tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12303) c93trl c93trr (by decide +kernel) c93trl_closed c93trr_closed
theorem c93t_closed : every (GhostNGram.checkLocal c93M c93S 2) c93t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c93tl c93tr (by decide +kernel) c93tl_closed c93tr_closed
noncomputable def c93 : VerifiedNonhalting4 := ⟨c93M,
  GhostNGram.check_neverHalts c93M c93S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c93t_closed)⟩
noncomputable def c94M : Machine 4 := unpackMachine4 3907159437
noncomputable def c94tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fdf03f430fc00ff000f1300f3c03c000c33030fc0c0f03c
noncomputable def c94tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300ffc03cf0c3fc30c0fc300fc830c3fc3f4c032f00cb30c3
noncomputable def c94t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c94tl c94tr
noncomputable def c94S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c94t⟩
theorem c94tl_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tl.values = true := by
  decide +kernel
theorem c94tr_closed : every (GhostNGram.checkLocal c94M c94S 2) c94tr.values = true := by
  decide +kernel
theorem c94t_closed : every (GhostNGram.checkLocal c94M c94S 2) c94t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c94tl c94tr (by decide +kernel) c94tl_closed c94tr_closed
noncomputable def c94 : VerifiedNonhalting4 := ⟨c94M,
  GhostNGram.check_neverHalts c94M c94S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c94t_closed)⟩
noncomputable def c95M : Machine 4 := unpackMachine4 5187159437
noncomputable def c95tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f30fc33f3c3c00c3c3030f00fc
noncomputable def c95tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc8cfdf3f40f1cff0ffcfff30f1
noncomputable def c95tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1020) c95tll c95tlr
noncomputable def c95tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0cff03c0cf0f3ffc3cf0cfc3c00cff2ffc80030f0c00f
noncomputable def c95t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c95tl c95tr
noncomputable def c95S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c95t⟩
theorem c95tll_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tll.values = true := by
  decide +kernel
theorem c95tlr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tlr.values = true := by
  decide +kernel
theorem c95tl_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1020) c95tll c95tlr (by decide +kernel) c95tll_closed c95tlr_closed
theorem c95tr_closed : every (GhostNGram.checkLocal c95M c95S 1) c95tr.values = true := by
  decide +kernel
theorem c95t_closed : every (GhostNGram.checkLocal c95M c95S 1) c95t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c95tl c95tr (by decide +kernel) c95tl_closed c95tr_closed
noncomputable def c95 : VerifiedNonhalting4 := ⟨c95M,
  GhostNGram.check_neverHalts c95M c95S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c95t_closed)⟩
noncomputable def c96M : Machine 4 := unpackMachine4 11587159437
noncomputable def c96tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c96tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f0f0c00f303c3f203c4cfdf3f4003
noncomputable def c96t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c96tl c96tr
noncomputable def c96S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c96t⟩
theorem c96tl_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tl.values = true := by
  decide +kernel
theorem c96tr_closed : every (GhostNGram.checkLocal c96M c96S 1) c96tr.values = true := by
  decide +kernel
theorem c96t_closed : every (GhostNGram.checkLocal c96M c96S 1) c96t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c96tl c96tr (by decide +kernel) c96tl_closed c96tr_closed
noncomputable def c96 : VerifiedNonhalting4 := ⟨c96M,
  GhostNGram.check_neverHalts c96M c96S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c96t_closed)⟩
noncomputable def c97M : Machine 4 := unpackMachine4 67175437
noncomputable def c97t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f3f43f203c4ffcfff0cfdf3f00fc33f0c3c00c3c30f0f03fc
noncomputable def c97S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c97t⟩
theorem c97t_closed : every (GhostNGram.checkLocal c97M c97S 1) c97t.values = true := by
  decide +kernel
noncomputable def c97 : VerifiedNonhalting4 := ⟨c97M,
  GhostNGram.check_neverHalts c97M c97S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c97t_closed)⟩
noncomputable def c98M : Machine 4 := unpackMachine4 67183437
noncomputable def c98tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c98tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33ff7ffd0fcbcfd03c43f133f43fd
noncomputable def c98t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c98tl c98tr
noncomputable def c98S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c98t⟩
theorem c98tl_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tl.values = true := by
  decide +kernel
theorem c98tr_closed : every (GhostNGram.checkLocal c98M c98S 1) c98tr.values = true := by
  decide +kernel
theorem c98t_closed : every (GhostNGram.checkLocal c98M c98S 1) c98t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c98tl c98tr (by decide +kernel) c98tl_closed c98tr_closed
noncomputable def c98 : VerifiedNonhalting4 := ⟨c98M,
  GhostNGram.check_neverHalts c98M c98S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c98t_closed)⟩
noncomputable def c99M : Machine 4 := unpackMachine4 70391437
noncomputable def c99tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc03c4c3fc003c403fc0c3f330fcc0ff300fc3c0f000fc0c0f000303c0c3f030cc0f0c0fc
noncomputable def c99tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33fc333f0c3fc303f0c33ceccf3b0fc3c0f38c3f200f3803f2cc3f4f0fdc0fc8c3ce
noncomputable def c99t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c99tl c99tr
noncomputable def c99S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c99t⟩
theorem c99tl_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tl.values = true := by
  decide +kernel
theorem c99tr_closed : every (GhostNGram.checkLocal c99M c99S 2) c99tr.values = true := by
  decide +kernel
theorem c99t_closed : every (GhostNGram.checkLocal c99M c99S 2) c99t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c99tl c99tr (by decide +kernel) c99tl_closed c99tr_closed
noncomputable def c99 : VerifiedNonhalting4 := ⟨c99M,
  GhostNGram.check_neverHalts c99M c99S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c99t_closed)⟩
noncomputable def c100M : Machine 4 := unpackMachine4 76791437
noncomputable def c100tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0fd003f700fd003c703fc30ff300f1cc3f0f03c0c3f3f030000c03030000f003fc
noncomputable def c100tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff0f3fc3c3f0f00c303f0ccfc3ccf38c0ce0cf38c3f200fcb03f2c003800c3
noncomputable def c100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50) c100tl c100tr
noncomputable def c100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c100t⟩
theorem c100tl_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tl.values = true := by
  decide +kernel
theorem c100tr_closed : every (GhostNGram.checkLocal c100M c100S 2) c100tr.values = true := by
  decide +kernel
theorem c100t_closed : every (GhostNGram.checkLocal c100M c100S 2) c100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50) c100tl c100tr (by decide +kernel) c100tl_closed c100tr_closed
noncomputable def c100 : VerifiedNonhalting4 := ⟨c100M,
  GhostNGram.check_neverHalts c100M c100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c100t_closed)⟩
noncomputable def c101M : Machine 4 := unpackMachine4 86391437
noncomputable def c101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfcfcf00fc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff383c30f3bffd0fc8fce0ff4cfdf3f7ffc0ff0ffc03c4ffd
noncomputable def c101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c101tl c101tr
noncomputable def c101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c101t⟩
theorem c101tl_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tl.values = true := by
  decide +kernel
theorem c101tr_closed : every (GhostNGram.checkLocal c101M c101S 1) c101tr.values = true := by
  decide +kernel
theorem c101t_closed : every (GhostNGram.checkLocal c101M c101S 1) c101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c101tl c101tr (by decide +kernel) c101tl_closed c101tr_closed
noncomputable def c101 : VerifiedNonhalting4 := ⟨c101M,
  GhostNGram.check_neverHalts c101M c101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c101t_closed)⟩
noncomputable def c102M : Machine 4 := unpackMachine4 89591437
noncomputable def c102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc4ffcfff3cfc03f0cfc0ff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cfceff3bcce0338cce0f380f23ff7ffd33f433d3cf7f3df3f43f2
noncomputable def c102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c102tl c102tr
noncomputable def c102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c102t⟩
theorem c102tl_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tl.values = true := by
  decide +kernel
theorem c102tr_closed : every (GhostNGram.checkLocal c102M c102S 1) c102tr.values = true := by
  decide +kernel
theorem c102t_closed : every (GhostNGram.checkLocal c102M c102S 1) c102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c102tl c102tr (by decide +kernel) c102tl_closed c102tr_closed
noncomputable def c102 : VerifiedNonhalting4 := ⟨c102M,
  GhostNGram.check_neverHalts c102M c102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c102t_closed)⟩
noncomputable def c103M : Machine 4 := unpackMachine4 92791437
noncomputable def c103tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c103tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c103tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c103tll c103tlr
noncomputable def c103trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380320cc83f20ff4ffd03f4cfdf3f7ffd
noncomputable def c103trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f3bfce030ff0ef03830e3c383ce
noncomputable def c103tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c103trl c103trr
noncomputable def c103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c103tl c103tr
noncomputable def c103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c103t⟩
theorem c103tll_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tll.values = true := by
  decide +kernel
theorem c103tlr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tlr.values = true := by
  decide +kernel
theorem c103tl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c103tll c103tlr (by decide +kernel) c103tll_closed c103tlr_closed
theorem c103trl_closed : every (GhostNGram.checkLocal c103M c103S 1) c103trl.values = true := by
  decide +kernel
theorem c103trr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103trr.values = true := by
  decide +kernel
theorem c103tr_closed : every (GhostNGram.checkLocal c103M c103S 1) c103tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c103trl c103trr (by decide +kernel) c103trl_closed c103trr_closed
theorem c103t_closed : every (GhostNGram.checkLocal c103M c103S 1) c103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c103tl c103tr (by decide +kernel) c103tl_closed c103tr_closed
noncomputable def c103 : VerifiedNonhalting4 := ⟨c103M,
  GhostNGram.check_neverHalts c103M c103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c103t_closed)⟩
noncomputable def c104M : Machine 4 := unpackMachine4 102391437
noncomputable def c104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffefff83f203c4cfdf3f43fe
noncomputable def c104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c104tl c104tr
noncomputable def c104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c104t⟩
theorem c104tl_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tl.values = true := by
  decide +kernel
theorem c104tr_closed : every (GhostNGram.checkLocal c104M c104S 1) c104tr.values = true := by
  decide +kernel
theorem c104t_closed : every (GhostNGram.checkLocal c104M c104S 1) c104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c104tl c104tr (by decide +kernel) c104tl_closed c104tr_closed
noncomputable def c104 : VerifiedNonhalting4 := ⟨c104M,
  GhostNGram.check_neverHalts c104M c104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c104t_closed)⟩
noncomputable def c105M : Machine 4 := unpackMachine4 105591437
noncomputable def c105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ff8ffefffbffd33f7cfd3ff43f2
noncomputable def c105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c105tl c105tr
noncomputable def c105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c105t⟩
theorem c105tl_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tl.values = true := by
  decide +kernel
theorem c105tr_closed : every (GhostNGram.checkLocal c105M c105S 1) c105tr.values = true := by
  decide +kernel
theorem c105t_closed : every (GhostNGram.checkLocal c105M c105S 1) c105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c105tl c105tr (by decide +kernel) c105tl_closed c105tr_closed
noncomputable def c105 : VerifiedNonhalting4 := ⟨c105M,
  GhostNGram.check_neverHalts c105M c105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c105t_closed)⟩
noncomputable def c106M : Machine 4 := unpackMachine4 118391437
noncomputable def c106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ff8ffefffbcfd03c43f133f43f2
noncomputable def c106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c106tl c106tr
noncomputable def c106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c106t⟩
theorem c106tl_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tl.values = true := by
  decide +kernel
theorem c106tr_closed : every (GhostNGram.checkLocal c106M c106S 1) c106tr.values = true := by
  decide +kernel
theorem c106t_closed : every (GhostNGram.checkLocal c106M c106S 1) c106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c106tl c106tr (by decide +kernel) c106tl_closed c106tr_closed
noncomputable def c106 : VerifiedNonhalting4 := ⟨c106M,
  GhostNGram.check_neverHalts c106M c106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c106t_closed)⟩
noncomputable def c107M : Machine 4 := unpackMachine4 121591437
noncomputable def c107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c3fe3ffbffe3ff7ffd33f7cfd0ff43f2
noncomputable def c107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c107tl c107tr
noncomputable def c107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c107t⟩
theorem c107tl_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tl.values = true := by
  decide +kernel
theorem c107tr_closed : every (GhostNGram.checkLocal c107M c107S 1) c107tr.values = true := by
  decide +kernel
theorem c107t_closed : every (GhostNGram.checkLocal c107M c107S 1) c107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c107tl c107tr (by decide +kernel) c107tl_closed c107tr_closed
noncomputable def c107 : VerifiedNonhalting4 := ⟨c107M,
  GhostNGram.check_neverHalts c107M c107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c107t_closed)⟩
noncomputable def c108M : Machine 4 := unpackMachine4 124791437
noncomputable def c108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffc33f3cfc0ff3c3c00c3c3030f00fc
noncomputable def c108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffefff83f203c4cfdf3f43fe
noncomputable def c108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c108tl c108tr
noncomputable def c108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c108t⟩
theorem c108tl_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tl.values = true := by
  decide +kernel
theorem c108tr_closed : every (GhostNGram.checkLocal c108M c108S 1) c108tr.values = true := by
  decide +kernel
theorem c108t_closed : every (GhostNGram.checkLocal c108M c108S 1) c108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c108tl c108tr (by decide +kernel) c108tl_closed c108tr_closed
noncomputable def c108 : VerifiedNonhalting4 := ⟨c108M,
  GhostNGram.check_neverHalts c108M c108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c108t_closed)⟩
noncomputable def c109M : Machine 4 := unpackMachine4 5187199437
noncomputable def c109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f70f133f7ffccff0ffc03c7cfcc3f0cfcf0f0030f0c0c3c03f03fc
noncomputable def c109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc33c00f033c3cf3f0c3c3cf0fff2cfc8ff2000ffc3
noncomputable def c109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c109tl c109tr
noncomputable def c109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c109t⟩
theorem c109tl_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tl.values = true := by
  decide +kernel
theorem c109tr_closed : every (GhostNGram.checkLocal c109M c109S 1) c109tr.values = true := by
  decide +kernel
theorem c109t_closed : every (GhostNGram.checkLocal c109M c109S 1) c109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c109tl c109tr (by decide +kernel) c109tl_closed c109tr_closed
noncomputable def c109 : VerifiedNonhalting4 := ⟨c109M,
  GhostNGram.check_neverHalts c109M c109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c109t_closed)⟩
noncomputable def c110M : Machine 4 := unpackMachine4 7747199437
noncomputable def c110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfcfcf00fc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f0fffd0fc83cf0ff4cfdf3f7ffc0ff0ffc03c4ffd
noncomputable def c110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c110tl c110tr
noncomputable def c110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c110t⟩
theorem c110tl_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tl.values = true := by
  decide +kernel
theorem c110tr_closed : every (GhostNGram.checkLocal c110M c110S 1) c110tr.values = true := by
  decide +kernel
theorem c110t_closed : every (GhostNGram.checkLocal c110M c110S 1) c110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c110tl c110tr (by decide +kernel) c110tl_closed c110tr_closed
noncomputable def c110 : VerifiedNonhalting4 := ⟨c110M,
  GhostNGram.check_neverHalts c110M c110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c110t_closed)⟩
noncomputable def c111M : Machine 4 := unpackMachine4 9027199437
noncomputable def c111tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c111tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c111tll c111tlr
noncomputable def c111trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffdfcf40fd03c433d3cf4cfd
noncomputable def c111trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf0fc80c30f0cccf
noncomputable def c111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c111trl c111trr
noncomputable def c111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c111tl c111tr
noncomputable def c111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c111t⟩
theorem c111tll_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tll.values = true := by
  decide +kernel
theorem c111tlr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tlr.values = true := by
  decide +kernel
theorem c111tl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c111tll c111tlr (by decide +kernel) c111tll_closed c111tlr_closed
theorem c111trl_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trl.values = true := by
  decide +kernel
theorem c111trr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111trr.values = true := by
  decide +kernel
theorem c111tr_closed : every (GhostNGram.checkLocal c111M c111S 1) c111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c111trl c111trr (by decide +kernel) c111trl_closed c111trr_closed
theorem c111t_closed : every (GhostNGram.checkLocal c111M c111S 1) c111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c111tl c111tr (by decide +kernel) c111tl_closed c111tr_closed
noncomputable def c111 : VerifiedNonhalting4 := ⟨c111M,
  GhostNGram.check_neverHalts c111M c111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c111t_closed)⟩
noncomputable def c112M : Machine 4 := unpackMachine4 11587199437
noncomputable def c112tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3cf3c03f0ffc3f3000c3c300cc00f0
noncomputable def c112tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc3cf3f3c03f3cfc
noncomputable def c112tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15420) c112tll c112tlr
noncomputable def c112trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30fc80030c0cffd0fc4cfdf3f7ffd
noncomputable def c112trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cf0f303fc0f0c3ff0f
noncomputable def c112tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15) c112trl c112trr
noncomputable def c112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c112tl c112tr
noncomputable def c112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c112t⟩
theorem c112tll_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tll.values = true := by
  decide +kernel
theorem c112tlr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tlr.values = true := by
  decide +kernel
theorem c112tl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15420) c112tll c112tlr (by decide +kernel) c112tll_closed c112tlr_closed
theorem c112trl_closed : every (GhostNGram.checkLocal c112M c112S 1) c112trl.values = true := by
  decide +kernel
theorem c112trr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112trr.values = true := by
  decide +kernel
theorem c112tr_closed : every (GhostNGram.checkLocal c112M c112S 1) c112tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15) c112trl c112trr (by decide +kernel) c112trl_closed c112trr_closed
theorem c112t_closed : every (GhostNGram.checkLocal c112M c112S 1) c112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c112tl c112tr (by decide +kernel) c112tl_closed c112tr_closed
noncomputable def c112 : VerifiedNonhalting4 := ⟨c112M,
  GhostNGram.check_neverHalts c112M c112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c112t_closed)⟩
noncomputable def c113M : Machine 4 := unpackMachine4 20547199437
noncomputable def c113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff0cfcf3f03fc30f3c3c00c3c300fc00fc
noncomputable def c113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0f0c3ff3fffcfd03c43f133f43f2
noncomputable def c113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16380) c113tl c113tr
noncomputable def c113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c113t⟩
theorem c113tl_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tl.values = true := by
  decide +kernel
theorem c113tr_closed : every (GhostNGram.checkLocal c113M c113S 1) c113tr.values = true := by
  decide +kernel
theorem c113t_closed : every (GhostNGram.checkLocal c113M c113S 1) c113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16380) c113tl c113tr (by decide +kernel) c113tl_closed c113tr_closed
noncomputable def c113 : VerifiedNonhalting4 := ⟨c113M,
  GhostNGram.check_neverHalts c113M c113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c113t_closed)⟩
noncomputable def c114M : Machine 4 := unpackMachine4 21827199437
noncomputable def c114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3c30ffcfff3ff7ffd33f7cfd0ff43f2
noncomputable def c114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c114tl c114tr
noncomputable def c114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c114t⟩
theorem c114tl_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tl.values = true := by
  decide +kernel
theorem c114tr_closed : every (GhostNGram.checkLocal c114M c114S 1) c114tr.values = true := by
  decide +kernel
theorem c114t_closed : every (GhostNGram.checkLocal c114M c114S 1) c114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c114tl c114tr (by decide +kernel) c114tl_closed c114tr_closed
noncomputable def c114 : VerifiedNonhalting4 := ⟨c114M,
  GhostNGram.check_neverHalts c114M c114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c114t_closed)⟩
noncomputable def c115M : Machine 4 := unpackMachine4 70255457
noncomputable def c115tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c430cd0c0c73031003c403fcc0ff3003c000c0003c300f0c3fc
noncomputable def c115tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc3cff0c0fc3c3f0ccfc30033b00ce00fcb03f230fc8c0ce
noncomputable def c115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c115tl c115tr
noncomputable def c115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c115t⟩
theorem c115tl_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tl.values = true := by
  decide +kernel
theorem c115tr_closed : every (GhostNGram.checkLocal c115M c115S 2) c115tr.values = true := by
  decide +kernel
theorem c115t_closed : every (GhostNGram.checkLocal c115M c115S 2) c115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c115tl c115tr (by decide +kernel) c115tl_closed c115tr_closed
noncomputable def c115 : VerifiedNonhalting4 := ⟨c115M,
  GhostNGram.check_neverHalts c115M c115S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c115t_closed)⟩
noncomputable def c116M : Machine 4 := unpackMachine4 73455457
noncomputable def c116tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33400f1c03c7000dc0ff0c3fc000c0c03c00ff33031
noncomputable def c116tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33fc3c3f0ccfc30ff0cc0ce00fcb03f230fc80fc3
noncomputable def c116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209101) c116tl c116tr
noncomputable def c116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c116t⟩
theorem c116tl_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tl.values = true := by
  decide +kernel
theorem c116tr_closed : every (GhostNGram.checkLocal c116M c116S 2) c116tr.values = true := by
  decide +kernel
theorem c116t_closed : every (GhostNGram.checkLocal c116M c116S 2) c116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209101) c116tl c116tr (by decide +kernel) c116tl_closed c116tr_closed
noncomputable def c116 : VerifiedNonhalting4 := ⟨c116M,
  GhostNGram.check_neverHalts c116M c116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c116t_closed)⟩
noncomputable def c117M : Machine 4 := unpackMachine4 76655457
noncomputable def c117tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc803f20c33400f1c03c730cd0c0c703fc30ff0c03c000c0003c00ff33031
noncomputable def c117tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fc3cff0f0fc3c030c0fc333f0f00ce3033b000e30fc8000e0033800c3
noncomputable def c117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c117tl c117tr
noncomputable def c117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c117t⟩
theorem c117tl_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tl.values = true := by
  decide +kernel
theorem c117tr_closed : every (GhostNGram.checkLocal c117M c117S 2) c117tr.values = true := by
  decide +kernel
theorem c117t_closed : every (GhostNGram.checkLocal c117M c117S 2) c117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c117tl c117tr (by decide +kernel) c117tl_closed c117tr_closed
noncomputable def c117 : VerifiedNonhalting4 := ⟨c117M,
  GhostNGram.check_neverHalts c117M c117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c117t_closed)⟩
noncomputable def c118M : Machine 4 := unpackMachine4 86255457
noncomputable def c118tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x8600ae5cc00117bba6c008a80ae9c0022b7bba7000043a79a9c00000000601158000058c00100196a7000416ee9b0
noncomputable def c118tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x43160016ee408a80038150001774f286b05800028145605bb97300865eee5cc45617bb97300000003281
noncomputable def c118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 35994396108) c118tll c118tlr
noncomputable def c118trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x653820010574d9540045dd3655022b774e1950c5def7bb9ac1602deee50c596f7bb9ac165bdeee6b05def7bb9
noncomputable def c118trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13c9d00d1585ef772e0000329d00d15816f772e45600015cb808600b772e02185bddcb80865ef772e
noncomputable def c118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 61313922) c118trl c118trr
noncomputable def c118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1152528382905) c118tl c118tr
noncomputable def c118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x74f37bdcb7b80b7bba77bb8b7700ae00ca00140018000), (unpackWindows 5 3 5 0x115456004300040000), c118t⟩
theorem c118tll_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tll.values = true := by
  decide +kernel
theorem c118tlr_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tlr.values = true := by
  decide +kernel
theorem c118tl_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 35994396108) c118tll c118tlr (by decide +kernel) c118tll_closed c118tlr_closed
theorem c118trl_closed : every (GhostNGram.checkLocal c118M c118S 2) c118trl.values = true := by
  decide +kernel
theorem c118trr_closed : every (GhostNGram.checkLocal c118M c118S 2) c118trr.values = true := by
  decide +kernel
theorem c118tr_closed : every (GhostNGram.checkLocal c118M c118S 2) c118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 61313922) c118trl c118trr (by decide +kernel) c118trl_closed c118trr_closed
theorem c118t_closed : every (GhostNGram.checkLocal c118M c118S 2) c118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1152528382905) c118tl c118tr (by decide +kernel) c118tl_closed c118tr_closed
noncomputable def c118 : VerifiedNonhalting4 := ⟨c118M,
  GhostNGram.check_neverHalts c118M c118S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c118t_closed)⟩
noncomputable def c119M : Machine 4 := unpackMachine4 89455457
noncomputable def c119tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x333f003fc303f0cf3c003f00cfc300f0c3f033fc0c0f0000c0c030333c0c33c
noncomputable def c119tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330f1cf3c400f10fcc73f310c3c43331cccc7303103ff0cffc00cc40f31
noncomputable def c119tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c119tll c119tlr
noncomputable def c119trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf33433cdcc3373f0d0c3343ccdccc37300d0cc373ff1ccfc43ff10c0343f0d
noncomputable def c119trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c303f0c0fce00f38c3ce33f38c0ce033380cf20ff373fcd00fc8ccce
noncomputable def c119tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209869) c119trl c119trr
noncomputable def c119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13297) c119tl c119tr
noncomputable def c119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c119t⟩
theorem c119tll_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tll.values = true := by
  decide +kernel
theorem c119tlr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tlr.values = true := by
  decide +kernel
theorem c119tl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c119tll c119tlr (by decide +kernel) c119tll_closed c119tlr_closed
theorem c119trl_closed : every (GhostNGram.checkLocal c119M c119S 2) c119trl.values = true := by
  decide +kernel
theorem c119trr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119trr.values = true := by
  decide +kernel
theorem c119tr_closed : every (GhostNGram.checkLocal c119M c119S 2) c119tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209869) c119trl c119trr (by decide +kernel) c119trl_closed c119trr_closed
theorem c119t_closed : every (GhostNGram.checkLocal c119M c119S 2) c119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13297) c119tl c119tr (by decide +kernel) c119tl_closed c119tr_closed
noncomputable def c119 : VerifiedNonhalting4 := ⟨c119M,
  GhostNGram.check_neverHalts c119M c119S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c119t_closed)⟩
noncomputable def c120M : Machine 4 := unpackMachine4 95855457
noncomputable def c120tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff0cff0300f0c0fc00fc0c3f0000c0c030303c00ff0
noncomputable def c120tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc433f1ccfc40ff1003c430f103ff0cffccc0c730f1
noncomputable def c120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50172) c120tll c120tlr
noncomputable def c120trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033b3fcd00fc80ff20cf3733cdcc03430cdcc3343fcd
noncomputable def c120trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc303c0c3f03cfc0c330330f380fce33f3b3303
noncomputable def c120tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c120trl c120trr
noncomputable def c120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c120tl c120tr
noncomputable def c120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c120t⟩
theorem c120tll_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tll.values = true := by
  decide +kernel
theorem c120tlr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tlr.values = true := by
  decide +kernel
theorem c120tl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50172) c120tll c120tlr (by decide +kernel) c120tll_closed c120tlr_closed
theorem c120trl_closed : every (GhostNGram.checkLocal c120M c120S 2) c120trl.values = true := by
  decide +kernel
theorem c120trr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120trr.values = true := by
  decide +kernel
theorem c120tr_closed : every (GhostNGram.checkLocal c120M c120S 2) c120tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c120trl c120trr (by decide +kernel) c120trl_closed c120trr_closed
theorem c120t_closed : every (GhostNGram.checkLocal c120M c120S 2) c120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c120tl c120tr (by decide +kernel) c120tl_closed c120tr_closed
noncomputable def c120 : VerifiedNonhalting4 := ⟨c120M,
  GhostNGram.check_neverHalts c120M c120S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c120t_closed)⟩
noncomputable def c121M : Machine 4 := unpackMachine4 102255457
noncomputable def c121tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03100ff330313c0c4f03c000c0c03ccc0f3f03c
noncomputable def c121tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0cf0fefc3f830fe0c33403f2303fb30fe
noncomputable def c121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c121tl c121tr
noncomputable def c121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c121t⟩
theorem c121tl_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tl.values = true := by
  decide +kernel
theorem c121tr_closed : every (GhostNGram.checkLocal c121M c121S 2) c121tr.values = true := by
  decide +kernel
theorem c121t_closed : every (GhostNGram.checkLocal c121M c121S 2) c121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c121tl c121tr (by decide +kernel) c121tl_closed c121tr_closed
noncomputable def c121 : VerifiedNonhalting4 := ⟨c121M,
  GhostNGram.check_neverHalts c121M c121S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c121t_closed)⟩
noncomputable def c122M : Machine 4 := unpackMachine4 105455457
noncomputable def c122t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f0c03fe30ff803f20c33730cd303fb30f1003c430f100ff00030300c0c03ccc0c7300d
noncomputable def c122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c122t⟩
theorem c122t_closed : every (GhostNGram.checkLocal c122M c122S 2) c122t.values = true := by
  decide +kernel
noncomputable def c122 : VerifiedNonhalting4 := ⟨c122M,
  GhostNGram.check_neverHalts c122M c122S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c122t_closed)⟩
noncomputable def c123M : Machine 4 := unpackMachine4 118255457
noncomputable def c123t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fe03f0c30cd03f3403f200ff33031000c033f0300f000f1
noncomputable def c123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c123t⟩
theorem c123t_closed : every (GhostNGram.checkLocal c123M c123S 2) c123t.values = true := by
  decide +kernel
noncomputable def c123 : VerifiedNonhalting4 := ⟨c123M,
  GhostNGram.check_neverHalts c123M c123S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c123t_closed)⟩
noncomputable def c124M : Machine 4 := unpackMachine4 121455457
noncomputable def c124tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffc733f103fc730f1003c430f10cfc4cffc30ff00ffc303f00030300c0c03c00ff33031
noncomputable def c124tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc303ff8cffe00ff80ff2303f8c3fecff3733cd0ff3730cdcc03430cd0cf3403f2
noncomputable def c124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c124tl c124tr
noncomputable def c124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c124t⟩
theorem c124tl_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tl.values = true := by
  decide +kernel
theorem c124tr_closed : every (GhostNGram.checkLocal c124M c124S 2) c124tr.values = true := by
  decide +kernel
theorem c124t_closed : every (GhostNGram.checkLocal c124M c124S 2) c124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c124tl c124tr (by decide +kernel) c124tl_closed c124tr_closed
noncomputable def c124 : VerifiedNonhalting4 := ⟨c124M,
  GhostNGram.check_neverHalts c124M c124S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c124t_closed)⟩
noncomputable def c125M : Machine 4 := unpackMachine4 127855457
noncomputable def c125tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f1cc0373031003c430f1303f003fc000c0c030300f0c3fc
noncomputable def c125tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcff0f33c303f0c3fc300ff8c3fecc33403f2303f833c3
noncomputable def c125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c125tl c125tr
noncomputable def c125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xcc3300), c125t⟩
theorem c125tl_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tl.values = true := by
  decide +kernel
theorem c125tr_closed : every (GhostNGram.checkLocal c125M c125S 2) c125tr.values = true := by
  decide +kernel
theorem c125t_closed : every (GhostNGram.checkLocal c125M c125S 2) c125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c125tl c125tr (by decide +kernel) c125tl_closed c125tr_closed
noncomputable def c125 : VerifiedNonhalting4 := ⟨c125M,
  GhostNGram.check_neverHalts c125M c125S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c125t_closed)⟩
noncomputable def c126M : Machine 4 := unpackMachine4 1347063457
noncomputable def c126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cdc0370f10034c0dc0c73fc00c70fc00c00fc0ff00f1
noncomputable def c126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cfcf0cff20f0cfc30fcb0f233c8fcd0f373cd03cb3f2
noncomputable def c126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c126tl c126tr
noncomputable def c126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c126t⟩
theorem c126tl_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tl.values = true := by
  decide +kernel
theorem c126tr_closed : every (GhostNGram.checkLocal c126M c126S 1) c126tr.values = true := by
  decide +kernel
theorem c126t_closed : every (GhostNGram.checkLocal c126M c126S 1) c126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c126tl c126tr (by decide +kernel) c126tl_closed c126tr_closed
noncomputable def c126 : VerifiedNonhalting4 := ⟨c126M,
  GhostNGram.check_neverHalts c126M c126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c126t_closed)⟩
noncomputable def c127M : Machine 4 := unpackMachine4 2627063457
noncomputable def c127tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cdc0370f10034c0dc0c73fc00c70fc00c00fc0ff00f1
noncomputable def c127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cfcf0cff20f0cfc30fcb0f233c8fcd0f373cd03cb3f2
noncomputable def c127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c127tl c127tr
noncomputable def c127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c127t⟩
theorem c127tl_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tl.values = true := by
  decide +kernel
theorem c127tr_closed : every (GhostNGram.checkLocal c127M c127S 1) c127tr.values = true := by
  decide +kernel
theorem c127t_closed : every (GhostNGram.checkLocal c127M c127S 1) c127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c127tl c127tr (by decide +kernel) c127tl_closed c127tr_closed
noncomputable def c127 : VerifiedNonhalting4 := ⟨c127M,
  GhostNGram.check_neverHalts c127M c127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c127t_closed)⟩
noncomputable def c128M : Machine 4 := unpackMachine4 5187063457
noncomputable def c128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf370cd3334c0d003700d03340f100c70310ff003003f30fccff30f1
noncomputable def c128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cf033c3cf3f0c3c3cf0c00f3fc83f2cfcb0f23f340f233c8003
noncomputable def c128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c128tl c128tr
noncomputable def c128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c128t⟩
theorem c128tl_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tl.values = true := by
  decide +kernel
theorem c128tr_closed : every (GhostNGram.checkLocal c128M c128S 1) c128tr.values = true := by
  decide +kernel
theorem c128t_closed : every (GhostNGram.checkLocal c128M c128S 1) c128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c128tl c128tr (by decide +kernel) c128tl_closed c128tr_closed
noncomputable def c128 : VerifiedNonhalting4 := ⟨c128M,
  GhostNGram.check_neverHalts c128M c128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c128t_closed)⟩
noncomputable def c129M : Machine 4 := unpackMachine4 14147063457
noncomputable def c129tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc73fc3ff3ffc33f3cfc00c00fcc3f03fc
noncomputable def c129tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccdf0340cdc33700d03c70f10034c0d
noncomputable def c129tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c129tll c129tlr
noncomputable def c129trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc8cf2f3c83f2ff340f20f373cd3f370f2
noncomputable def c129trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fff3ff3ffcfc3ffc83c3cf0ffc3
noncomputable def c129tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c129trl c129trr
noncomputable def c129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c129tl c129tr
noncomputable def c129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c129t⟩
theorem c129tll_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tll.values = true := by
  decide +kernel
theorem c129tlr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tlr.values = true := by
  decide +kernel
theorem c129tl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c129tll c129tlr (by decide +kernel) c129tll_closed c129tlr_closed
theorem c129trl_closed : every (GhostNGram.checkLocal c129M c129S 1) c129trl.values = true := by
  decide +kernel
theorem c129trr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129trr.values = true := by
  decide +kernel
theorem c129tr_closed : every (GhostNGram.checkLocal c129M c129S 1) c129tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c129trl c129trr (by decide +kernel) c129trl_closed c129trr_closed
theorem c129t_closed : every (GhostNGram.checkLocal c129M c129S 1) c129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c129tl c129tr (by decide +kernel) c129tl_closed c129tr_closed
noncomputable def c129 : VerifiedNonhalting4 := ⟨c129M,
  GhostNGram.check_neverHalts c129M c129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c129t_closed)⟩
noncomputable def c130M : Machine 4 := unpackMachine4 15427063457
noncomputable def c130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cdc0370f10034c0dc0c73fc00c70fc00c00fc0ff00f1
noncomputable def c130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffcf0cff20f0cfc30fcb0f233c8fcd0f373cd03cb3f2
noncomputable def c130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c130tl c130tr
noncomputable def c130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c130t⟩
theorem c130tl_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tl.values = true := by
  decide +kernel
theorem c130tr_closed : every (GhostNGram.checkLocal c130M c130S 1) c130tr.values = true := by
  decide +kernel
theorem c130t_closed : every (GhostNGram.checkLocal c130M c130S 1) c130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c130tl c130tr (by decide +kernel) c130tl_closed c130tr_closed
noncomputable def c130 : VerifiedNonhalting4 := ⟨c130M,
  GhostNGram.check_neverHalts c130M c130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c130t_closed)⟩
noncomputable def c131M : Machine 4 := unpackMachine4 20547063457
noncomputable def c131tlll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xcdb36abfb3cd445b36abfb3cd4b5b36abfb3cd4466d6abfb3cd4b5ad6abfb3cd4cdad6abfb3cd4b66d6abfb3cd4022d6abfb3cd482bd600005cd400116abfb3cd40233600005cd400000000001800000800065c9c62bd600005cd445ad6abfb3cd4
noncomputable def c131tllr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x57b50000002810000000003281cdb3000000281cc15e016afed84660a00000281f5b30000002814315e016afed8466d9016afed8b66d9016afed8b5ad9016afed8022d9016afed845ad9016afed8cdad9016afed8b315e016afed8
noncomputable def c131tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1206909599448) c131tlll c131tllr
noncomputable def c131tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0xb66d92d5fd84db5ad92d5fd84dcdad92d5fd84d022d92d5fd84dcd98a000b5f3db660a000b5f3d45ad92d5fd84d4598a000b5f3d00119000038150218a000b5f3d62bda00000815466d90000081557ad90000081582bda00000815b598a000b5f3d
noncomputable def c131tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xb5b362d5fd665cdb362d5fd665023362d5fd665466d62d5fd665b66d62d5fd66545b362d5fd665b5ad62d5fd665022d62d5fd66545ad62d5fd665000082d5fd665b315e00005d55cc15e00005d55001162d5fd665cdad62d5fd665
noncomputable def c131tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1180179703553365) c131tlrl c131tlrr
noncomputable def c131tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 38689065403661) c131tll c131tlr
noncomputable def c131trll : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x65382cd98a2d5fd9f9b660a2d5fd9f94598a2d5fd9f9cdb30016af5750218a2d5fd9f9b598a2d5fd9f945b30016af575466cc016af575b66cc016af575b5acc016af575022cc016af57545acc016af575cdacc016af575b5b30016af575
noncomputable def c131trlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0x57ad900005ac262bda00005ac2466d900005ac2b5b30abfb3aaacdb30abfb3aaab66d900005ac2b66ccabfb3aaacdaccabfb3aaa466ccabfb3aaa45accabfb3aaa0010cabfb3aaa022ccabfb3aaab5accabfb3aaa45b30abfb3aaa
noncomputable def c131trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 38689065425578) c131trll c131trlr
noncomputable def c131trrl : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xcdb367f675b3300119000b5b4345b367f675b33b66d67f675b33023367f675b33b5b367f675b33cdad67f675b3345ad67f675b33b5ad67f675b33001167f675b330000000ca7403000087f675b33022d67f675b33466d67f675b33
noncomputable def c131trrr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 14 0xb315e000b5b6bcc15e000b5b6b82bd6000b57e7cdb36000b57e762bd6000b57e74315e000b5b6b45b36000b57e7b66d97f675b4302336000b57e7cdad97f675b4345ad97f675b43b5ad97f675b43466d97f675b43b5b36000b57e7
noncomputable def c131trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 38317540727619) c131trrl c131trrr
noncomputable def c131tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2300015116573378) c131trl c131trr
noncomputable def c131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1151075022197) c131tl c131tr
noncomputable def c131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 4 5 0x2d5fd000b5abfb3016af00065000050000300000), (unpackWindows 44 4 5 0xcc15eb315e4315e82bda62bda57ad9b66d9466d9cdad9b5ad945ad9022d90011982bd662bd6cdb36b5b3645b3602336b66d6466d6cdad6b5ad645ad6022d600116cdb30b5b3045b3002330b66cc466cccdaccb5acc45acc022cc0010cb660acd98ab598a4598a0218a0000800000), c131t⟩
theorem c131tlll_closed : every (GhostNGram.checkLocal c131M c131S 3) c131tlll.values = true := by
  decide +kernel
theorem c131tllr_closed : every (GhostNGram.checkLocal c131M c131S 3) c131tllr.values = true := by
  decide +kernel
theorem c131tll_closed : every (GhostNGram.checkLocal c131M c131S 3) c131tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1206909599448) c131tlll c131tllr (by decide +kernel) c131tlll_closed c131tllr_closed
theorem c131tlrl_closed : every (GhostNGram.checkLocal c131M c131S 3) c131tlrl.values = true := by
  decide +kernel
theorem c131tlrr_closed : every (GhostNGram.checkLocal c131M c131S 3) c131tlrr.values = true := by
  decide +kernel
theorem c131tlr_closed : every (GhostNGram.checkLocal c131M c131S 3) c131tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1180179703553365) c131tlrl c131tlrr (by decide +kernel) c131tlrl_closed c131tlrr_closed
theorem c131tl_closed : every (GhostNGram.checkLocal c131M c131S 3) c131tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 38689065403661) c131tll c131tlr (by decide +kernel) c131tll_closed c131tlr_closed
theorem c131trll_closed : every (GhostNGram.checkLocal c131M c131S 3) c131trll.values = true := by
  decide +kernel
theorem c131trlr_closed : every (GhostNGram.checkLocal c131M c131S 3) c131trlr.values = true := by
  decide +kernel
theorem c131trl_closed : every (GhostNGram.checkLocal c131M c131S 3) c131trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 38689065425578) c131trll c131trlr (by decide +kernel) c131trll_closed c131trlr_closed
theorem c131trrl_closed : every (GhostNGram.checkLocal c131M c131S 3) c131trrl.values = true := by
  decide +kernel
theorem c131trrr_closed : every (GhostNGram.checkLocal c131M c131S 3) c131trrr.values = true := by
  decide +kernel
theorem c131trr_closed : every (GhostNGram.checkLocal c131M c131S 3) c131trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 38317540727619) c131trrl c131trrr (by decide +kernel) c131trrl_closed c131trrr_closed
theorem c131tr_closed : every (GhostNGram.checkLocal c131M c131S 3) c131tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2300015116573378) c131trl c131trr (by decide +kernel) c131trl_closed c131trr_closed
theorem c131t_closed : every (GhostNGram.checkLocal c131M c131S 3) c131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1151075022197) c131tl c131tr (by decide +kernel) c131tl_closed c131tr_closed
noncomputable def c131 : VerifiedNonhalting4 := ⟨c131M,
  GhostNGram.check_neverHalts c131M c131S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c131t_closed)⟩
noncomputable def c132M : Machine 4 := unpackMachine4 23107063457
noncomputable def c132tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cdc0370f10034c0dc0c73fc00c70fc00c00fc0ff00f1
noncomputable def c132tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffcf0cff20f0cfc30fcb0f233c8fcd0f373cd03cb3f2
noncomputable def c132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c132tl c132tr
noncomputable def c132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c132t⟩
theorem c132tl_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tl.values = true := by
  decide +kernel
theorem c132tr_closed : every (GhostNGram.checkLocal c132M c132S 1) c132tr.values = true := by
  decide +kernel
theorem c132t_closed : every (GhostNGram.checkLocal c132M c132S 1) c132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c132tl c132tr (by decide +kernel) c132tl_closed c132tr_closed
noncomputable def c132 : VerifiedNonhalting4 := ⟨c132M,
  GhostNGram.check_neverHalts c132M c132S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c132t_closed)⟩
noncomputable def c133M : Machine 4 := unpackMachine4 24387063457
noncomputable def c133tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3370cdc0370f10034c0dc0c73fc00c70fc00c00fc0ff00f1
noncomputable def c133tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff3ffcf0cff20f0cfc30fcb0f233c8fcd0f373cd03cb3f2
noncomputable def c133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c133tl c133tr
noncomputable def c133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c133t⟩
theorem c133tl_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tl.values = true := by
  decide +kernel
theorem c133tr_closed : every (GhostNGram.checkLocal c133M c133S 1) c133tr.values = true := by
  decide +kernel
theorem c133t_closed : every (GhostNGram.checkLocal c133M c133S 1) c133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c133tl c133tr (by decide +kernel) c133tl_closed c133tr_closed
noncomputable def c133 : VerifiedNonhalting4 := ⟨c133M,
  GhostNGram.check_neverHalts c133M c133S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c133t_closed)⟩
noncomputable def c134M : Machine 4 := unpackMachine4 73471457
noncomputable def c134tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3031c0ff0c3fcc00c4c0fc000c0003c300f003fc
noncomputable def c134tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0320c33730cd000cb000d003c700f100037300d
noncomputable def c134tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208945) c134tll c134tlr
noncomputable def c134trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c3c0338c0ce0030cc00e00fcb03f230fc800ce
noncomputable def c134trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0ccfc30ff0c0fc3cc30c33c3ccf0f0fc3
noncomputable def c134tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12483) c134trl c134trr
noncomputable def c134t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c134tl c134tr
noncomputable def c134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c134t⟩
theorem c134tll_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tll.values = true := by
  decide +kernel
theorem c134tlr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tlr.values = true := by
  decide +kernel
theorem c134tl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208945) c134tll c134tlr (by decide +kernel) c134tll_closed c134tlr_closed
theorem c134trl_closed : every (GhostNGram.checkLocal c134M c134S 2) c134trl.values = true := by
  decide +kernel
theorem c134trr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134trr.values = true := by
  decide +kernel
theorem c134tr_closed : every (GhostNGram.checkLocal c134M c134S 2) c134tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12483) c134trl c134trr (by decide +kernel) c134trl_closed c134trr_closed
theorem c134t_closed : every (GhostNGram.checkLocal c134M c134S 2) c134t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c134tl c134tr (by decide +kernel) c134tl_closed c134tr_closed
noncomputable def c134 : VerifiedNonhalting4 := ⟨c134M,
  GhostNGram.check_neverHalts c134M c134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c134t_closed)⟩
noncomputable def c135M : Machine 4 := unpackMachine4 79871457
noncomputable def c135tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f2c03c430cdcc334c3fc000c003fcc0ff000f1
noncomputable def c135tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0ccfc30ff0c0fc330fc8c00ec000f0fc3
noncomputable def c135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c135tl c135tr
noncomputable def c135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c135t⟩
theorem c135tl_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tl.values = true := by
  decide +kernel
theorem c135tr_closed : every (GhostNGram.checkLocal c135M c135S 2) c135tr.values = true := by
  decide +kernel
theorem c135t_closed : every (GhostNGram.checkLocal c135M c135S 2) c135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c135tl c135tr (by decide +kernel) c135tl_closed c135tr_closed
noncomputable def c135 : VerifiedNonhalting4 := ⟨c135M,
  GhostNGram.check_neverHalts c135M c135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c135t_closed)⟩
noncomputable def c136M : Machine 4 := unpackMachine4 86271457
noncomputable def c136t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c03f200038c00e003c400cd000c0303000ff030cd
noncomputable def c136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c136t⟩
theorem c136t_closed : every (GhostNGram.checkLocal c136M c136S 2) c136t.values = true := by
  decide +kernel
noncomputable def c136 : VerifiedNonhalting4 := ⟨c136M,
  GhostNGram.check_neverHalts c136M c136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c136t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
