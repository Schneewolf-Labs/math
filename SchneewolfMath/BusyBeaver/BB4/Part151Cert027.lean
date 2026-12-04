import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c2691M : Machine 4 := unpackMachine4 18050292677
noncomputable def c2691tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1632efb350b1ccbbecd42c72cefb35239cb3becd4ce72cefb350ab38072ea0000b2eea2b1f62800018000000000600e828000180000a0001630058b3becd4
noncomputable def c2691tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16740003915abec000e456afb00002810000000ca06afb000060d8d5e01cbb633578072ed8ce732efb352357800ced8cd5e0033b616740000281
noncomputable def c2691tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2447271259348) c2691tll c2691tlr
noncomputable def c2691trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x239c819daface720676be8055800038201623976ba8b1c819dafa2c6a3977cf639a8e5df3d2c6a0677cf639a819df3dce6a0677cf739a8e5df3d
noncomputable def c2691trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x239a80727f7ce6a01c9fde39a800c7f7ce6a0031fdcb1a80727f7cd5e0002cce3578003b4b8e723976beb39c8e5dafa2ace000100f3578003b4b
noncomputable def c2691tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 763579718394) c2691trl c2691trr
noncomputable def c2691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22966295837) c2691tl c2691tr
noncomputable def c2691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x72e819d00e400300018000), (unpackWindows 15 3 5 0x19ce639c9639abed9cd639a963501639abe35780ab59d0559c0028000), c2691t⟩
theorem c2691tll_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691tll.values = true := by
  decide +kernel
theorem c2691tlr_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691tlr.values = true := by
  decide +kernel
theorem c2691tl_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2447271259348) c2691tll c2691tlr (by decide +kernel) c2691tll_closed c2691tlr_closed
theorem c2691trl_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691trl.values = true := by
  decide +kernel
theorem c2691trr_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691trr.values = true := by
  decide +kernel
theorem c2691tr_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 763579718394) c2691trl c2691trr (by decide +kernel) c2691trl_closed c2691trr_closed
theorem c2691t_closed : every (GhostNGram.checkLocal c2691M c2691S 2) c2691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22966295837) c2691tl c2691tr (by decide +kernel) c2691tl_closed c2691tr_closed
noncomputable def c2691 : VerifiedNonhalting4 := ⟨c2691M,
  GhostNGram.check_neverHalts c2691M c2691S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2691t_closed)⟩
noncomputable def c2692M : Machine 4 := unpackMachine4 21890292677
noncomputable def c2692tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0cd0c334f0cd003c7f33cf00c7c0cd0ccf0303c00cf0f330000c33030fccc0f33c
noncomputable def c2692tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ccfff33f3c0fffcf2fc00ff03f0f3c8f0f2fc3c8f0323f337fccd0c3c8fcf2
noncomputable def c2692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c2692tl c2692tr
noncomputable def c2692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x3f3c3f00), c2692t⟩
theorem c2692tl_closed : every (GhostNGram.checkLocal c2692M c2692S 2) c2692tl.values = true := by
  decide +kernel
theorem c2692tr_closed : every (GhostNGram.checkLocal c2692M c2692S 2) c2692tr.values = true := by
  decide +kernel
theorem c2692t_closed : every (GhostNGram.checkLocal c2692M c2692S 2) c2692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c2692tl c2692tr (by decide +kernel) c2692tl_closed c2692tr_closed
noncomputable def c2692 : VerifiedNonhalting4 := ⟨c2692M,
  GhostNGram.check_neverHalts c2692M c2692S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2692t_closed)⟩
noncomputable def c2693M : Machine 4 := unpackMachine4 24450292677
noncomputable def c2693tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcf3c0310ccf0f33cfccf00f300c0f0f330000c33030fccc0033c
noncomputable def c2693tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfc3c83cf23c0c830f23c3cbfccd00f343ccd033c7c0cd3f3340fcd
noncomputable def c2693tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2693tll c2693tlr
noncomputable def c2693trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcfc30ff3ccfff33f3fcfc0fc33c0fcfff2ff3c8f3f2fc00ff03f
noncomputable def c2693trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffc03ff0cffcfcfffc3fc3cffff3fcf3ff
noncomputable def c2693tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61695) c2693trl c2693trr
noncomputable def c2693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64754) c2693tl c2693tr
noncomputable def c2693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 5 3 2 0x3f3c3f00), c2693t⟩
theorem c2693tll_closed : every (GhostNGram.checkLocal c2693M c2693S 2) c2693tll.values = true := by
  decide +kernel
theorem c2693tlr_closed : every (GhostNGram.checkLocal c2693M c2693S 2) c2693tlr.values = true := by
  decide +kernel
theorem c2693tl_closed : every (GhostNGram.checkLocal c2693M c2693S 2) c2693tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2693tll c2693tlr (by decide +kernel) c2693tll_closed c2693tlr_closed
theorem c2693trl_closed : every (GhostNGram.checkLocal c2693M c2693S 2) c2693trl.values = true := by
  decide +kernel
theorem c2693trr_closed : every (GhostNGram.checkLocal c2693M c2693S 2) c2693trr.values = true := by
  decide +kernel
theorem c2693tr_closed : every (GhostNGram.checkLocal c2693M c2693S 2) c2693tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61695) c2693trl c2693trr (by decide +kernel) c2693trl_closed c2693trr_closed
theorem c2693t_closed : every (GhostNGram.checkLocal c2693M c2693S 2) c2693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64754) c2693tl c2693tr (by decide +kernel) c2693tl_closed c2693tr_closed
noncomputable def c2693 : VerifiedNonhalting4 := ⟨c2693M,
  GhostNGram.check_neverHalts c2693M c2693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2693t_closed)⟩
noncomputable def c2694M : Machine 4 := unpackMachine4 130308677
noncomputable def c2694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cdc3c700d033703100c0c3030f00f1
noncomputable def c2694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf30fc03330cf32f0c8332cccbf32
noncomputable def c2694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2694tl c2694tr
noncomputable def c2694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2694t⟩
theorem c2694tl_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tl.values = true := by
  decide +kernel
theorem c2694tr_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694tr.values = true := by
  decide +kernel
theorem c2694t_closed : every (GhostNGram.checkLocal c2694M c2694S 1) c2694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2694tl c2694tr (by decide +kernel) c2694tl_closed c2694tr_closed
noncomputable def c2694 : VerifiedNonhalting4 := ⟨c2694M,
  GhostNGram.check_neverHalts c2694M c2694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2694t_closed)⟩
noncomputable def c2695M : Machine 4 := unpackMachine4 130316677
noncomputable def c2695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c0ff030c0fc32f00f30303340f1c3c4c3c00c0c30c0c70cd
noncomputable def c2695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2695t⟩
theorem c2695t_closed : every (GhostNGram.checkLocal c2695M c2695S 1) c2695t.values = true := by
  decide +kernel
noncomputable def c2695 : VerifiedNonhalting4 := ⟨c2695M,
  GhostNGram.check_neverHalts c2695M c2695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2695t_closed)⟩
noncomputable def c2696M : Machine 4 := unpackMachine4 24450356677
noncomputable def c2696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3030f00f1
noncomputable def c2696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fcc3f03fcfc3f00c3c3cf0ffc3
noncomputable def c2696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2696tl c2696tr
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2696t⟩
theorem c2696tl_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tl.values = true := by
  decide +kernel
theorem c2696tr_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696tr.values = true := by
  decide +kernel
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 1) c2696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2696tl c2696tr (by decide +kernel) c2696tl_closed c2696tr_closed
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 133572677
noncomputable def c2697tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f3ff0c0f0c3c0fc33f000c303030c0ff0
noncomputable def c2697tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff303103c73fc33f3cfc0ff0ffc
noncomputable def c2697tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c2697tll c2697tlr
noncomputable def c2697trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ff70fd0ff73fd3fc7ff1f3c43f1cfc40fd
noncomputable def c2697trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f338fceff3bc0e30cbc323038cce
noncomputable def c2697tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2697trl c2697trr
noncomputable def c2697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2697tl c2697tr
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2697t⟩
theorem c2697tll_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tll.values = true := by
  decide +kernel
theorem c2697tlr_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tlr.values = true := by
  decide +kernel
theorem c2697tl_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c2697tll c2697tlr (by decide +kernel) c2697tll_closed c2697tlr_closed
theorem c2697trl_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697trl.values = true := by
  decide +kernel
theorem c2697trr_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697trr.values = true := by
  decide +kernel
theorem c2697tr_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2697trl c2697trr (by decide +kernel) c2697trl_closed c2697trr_closed
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 1) c2697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2697tl c2697tr (by decide +kernel) c2697tl_closed c2697tr_closed
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 136772677
noncomputable def c2698tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ccfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c2698tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ffcf3f03fccff3ffc
noncomputable def c2698tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2698tll c2698tlr
noncomputable def c2698trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff70fd0ff703dcfc4ff1ffc40fd
noncomputable def c2698trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff38ccefff7c32f03bcce
noncomputable def c2698tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2698trl c2698trr
noncomputable def c2698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2698tl c2698tr
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2698t⟩
theorem c2698tll_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tll.values = true := by
  decide +kernel
theorem c2698tlr_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tlr.values = true := by
  decide +kernel
theorem c2698tl_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2698tll c2698tlr (by decide +kernel) c2698tll_closed c2698tlr_closed
theorem c2698trl_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698trl.values = true := by
  decide +kernel
theorem c2698trr_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698trr.values = true := by
  decide +kernel
theorem c2698tr_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2698trl c2698trr (by decide +kernel) c2698trl_closed c2698trr_closed
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 1) c2698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2698tl c2698tr (by decide +kernel) c2698tl_closed c2698tr_closed
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 139972677
noncomputable def c2699tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff0c3c33f3cfccfc0ff000c0c300fc3ff0
noncomputable def c2699tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f73f13fc7ff103c70f13ff3ffcc0c43f1
noncomputable def c2699tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13308) c2699tll c2699tlr
noncomputable def c2699trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bc32003b00efff40320ff73fd3ff7032
noncomputable def c2699trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c033f3bfce300c3cec338ccef33b3ce
noncomputable def c2699tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2699trl c2699trr
noncomputable def c2699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2699tl c2699tr
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2699t⟩
theorem c2699tll_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tll.values = true := by
  decide +kernel
theorem c2699tlr_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tlr.values = true := by
  decide +kernel
theorem c2699tl_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13308) c2699tll c2699tlr (by decide +kernel) c2699tll_closed c2699tlr_closed
theorem c2699trl_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699trl.values = true := by
  decide +kernel
theorem c2699trr_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699trr.values = true := by
  decide +kernel
theorem c2699tr_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2699trl c2699trr (by decide +kernel) c2699trl_closed c2699trr_closed
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 1) c2699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2699tl c2699tr (by decide +kernel) c2699tl_closed c2699tr_closed
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 152772677
noncomputable def c2700tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x51e328159d0000e65567400002812ace01cf280002cf376ac0000000ca04002d28f58c00014a3e250000528f18000000000600e828000180000a0001630000668f894
noncomputable def c2700tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15a39e6978ab3800040301579a528f8008e694a3e00233cd28f8055800038201574a528f800052947c5000b4a51eb4002cf347b500019a51f14008d294a3e
noncomputable def c2700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22966410141) c2700tl c2700tr
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1cf33cd334a529400e74a3c0018000), (unpackWindows 5 3 5 0xab59d0559c0028000), c2700t⟩
theorem c2700tl_closed : every (GhostNGram.checkLocal c2700M c2700S 2) c2700tl.values = true := by
  decide +kernel
theorem c2700tr_closed : every (GhostNGram.checkLocal c2700M c2700S 2) c2700tr.values = true := by
  decide +kernel
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 2) c2700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22966410141) c2700tl c2700tr (by decide +kernel) c2700tl_closed c2700tr_closed
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 155972677
noncomputable def c2701tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x1fb8ca05674000389559d00000a04fcde63fcd0000ffcc7fc00000003281000b1fddab0002c7f758c2ace01c7e8000047f718000000000600e828000180000a0001630fcd8e3fcd0
noncomputable def c2701tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2ace000100c003fe8ee4b015798fe9780558e3fa5e015a38fe978056e63fa5e000b1fd1cb800051d23820001fa3a45807e47f98ed000198fee7407e47f4db901560000e08002c7f4736
noncomputable def c2701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22966172573) c2701tl c2701tr
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x331f8e3f8ff31fde3fa7f3100e3fa380018000), (unpackWindows 7 3 5 0x3f0055ace82ace001c0028000), c2701t⟩
theorem c2701tl_closed : every (GhostNGram.checkLocal c2701M c2701S 2) c2701tl.values = true := by
  decide +kernel
theorem c2701tr_closed : every (GhostNGram.checkLocal c2701M c2701S 2) c2701tr.values = true := by
  decide +kernel
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 2) c2701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22966172573) c2701tl c2701tr (by decide +kernel) c2701tl_closed c2701tr_closed
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 165572677
noncomputable def c2702tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f03f000c0c30f0c33f0
noncomputable def c2702tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ffcf3f03fccff3ffc
noncomputable def c2702tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2702tll c2702tlr
noncomputable def c2702trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fdcfc4ff1ffc70fd
noncomputable def c2702trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cffefff8cfefff7c32f0fbcfe
noncomputable def c2702tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2702trl c2702trr
noncomputable def c2702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2702tl c2702tr
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2702t⟩
theorem c2702tll_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tll.values = true := by
  decide +kernel
theorem c2702tlr_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tlr.values = true := by
  decide +kernel
theorem c2702tl_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2702tll c2702tlr (by decide +kernel) c2702tll_closed c2702tlr_closed
theorem c2702trl_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702trl.values = true := by
  decide +kernel
theorem c2702trr_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702trr.values = true := by
  decide +kernel
theorem c2702tr_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2702trl c2702trr (by decide +kernel) c2702trl_closed c2702trr_closed
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 1) c2702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2702tl c2702tr (by decide +kernel) c2702tl_closed c2702tr_closed
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 168772677
noncomputable def c2703tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfc3fc3ff030f03f000c0c30f0c33f0
noncomputable def c2703tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1f0c40f1c3c7ffc0ff33fc3ff3031
noncomputable def c2703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2703tll c2703tlr
noncomputable def c2703trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd33f7cfd0ff40fd3fc7ff1f0f70fd
noncomputable def c2703trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cffefff8cfefff7c32f0fbcfe
noncomputable def c2703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2703trl c2703trr
noncomputable def c2703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2703tl c2703tr
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2703t⟩
theorem c2703tll_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703tll.values = true := by
  decide +kernel
theorem c2703tlr_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703tlr.values = true := by
  decide +kernel
theorem c2703tl_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2703tll c2703tlr (by decide +kernel) c2703tll_closed c2703tlr_closed
theorem c2703trl_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703trl.values = true := by
  decide +kernel
theorem c2703trr_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703trr.values = true := by
  decide +kernel
theorem c2703tr_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2703trl c2703trr (by decide +kernel) c2703trl_closed c2703trr_closed
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 1) c2703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2703tl c2703tr (by decide +kernel) c2703tl_closed c2703tr_closed
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 171972677
noncomputable def c2704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c703103c4ffc0ff33fcfff0cfcffc0c3ccfc003030c03f03fc3cfc
noncomputable def c2704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cffefff8cfef0cbc3ef3f8ffd0ff73fd03f73f13fc7ff1c3f7ffd
noncomputable def c2704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2704tl c2704tr
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2704t⟩
theorem c2704tl_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704tl.values = true := by
  decide +kernel
theorem c2704tr_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704tr.values = true := by
  decide +kernel
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 1) c2704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2704tl c2704tr (by decide +kernel) c2704tl_closed c2704tr_closed
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 181572677
noncomputable def c2705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c703103c4ffc0ff33fcfff0cfcffc0c3ccfc003030c03f03fc3cfc
noncomputable def c2705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cffefff8cfef0cbc3ef3f8ffd0ff73fd03f73f13fc7ff1c3f7ffd
noncomputable def c2705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2705tl c2705tr
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2705t⟩
theorem c2705tl_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tl.values = true := by
  decide +kernel
theorem c2705tr_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705tr.values = true := by
  decide +kernel
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 1) c2705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2705tl c2705tr (by decide +kernel) c2705tl_closed c2705tr_closed
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 184772677
noncomputable def c2706tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f3ff030f33f000c0c300fc0ff0
noncomputable def c2706tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f1c3c7ffc0ff33fc3ff3031
noncomputable def c2706tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2706tll c2706tlr
noncomputable def c2706trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fd3fc7ff103f4cfd
noncomputable def c2706trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cffefff8cfefff7c32f0fbcfe
noncomputable def c2706tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2706trl c2706trr
noncomputable def c2706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2706tl c2706tr
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2706t⟩
theorem c2706tll_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tll.values = true := by
  decide +kernel
theorem c2706tlr_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tlr.values = true := by
  decide +kernel
theorem c2706tl_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2706tll c2706tlr (by decide +kernel) c2706tll_closed c2706tlr_closed
theorem c2706trl_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706trl.values = true := by
  decide +kernel
theorem c2706trr_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706trr.values = true := by
  decide +kernel
theorem c2706tr_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2706trl c2706trr (by decide +kernel) c2706trl_closed c2706trr_closed
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 1) c2706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2706tl c2706tr (by decide +kernel) c2706tl_closed c2706tr_closed
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 133580677
noncomputable def c2707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c7cfcc0c40f130f3c3c00c303030c0cfc
noncomputable def c2707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00f0fdf0cbc0e3fc7ff1f3c43f1cfc40fd
noncomputable def c2707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2707tl c2707tr
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2707t⟩
theorem c2707tl_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tl.values = true := by
  decide +kernel
theorem c2707tr_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tr.values = true := by
  decide +kernel
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2707tl c2707tr (by decide +kernel) c2707tl_closed c2707tr_closed
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 136780677
noncomputable def c2708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4cfc00c0c3030f3cfc
noncomputable def c2708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc32f0380fdcfc4ff1ffc70fd
noncomputable def c2708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2708tl c2708tr
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2708t⟩
theorem c2708tl_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tl.values = true := by
  decide +kernel
theorem c2708tr_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tr.values = true := by
  decide +kernel
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2708tl c2708tr (by decide +kernel) c2708tl_closed c2708tr_closed
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 139980677
noncomputable def c2709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c4cfc00c0c3030f3cfc
noncomputable def c2709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f0cbc0e300f0fd3fc7ff103f7032
noncomputable def c2709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2709tl c2709tr
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2709t⟩
theorem c2709tl_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tl.values = true := by
  decide +kernel
theorem c2709tr_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tr.values = true := by
  decide +kernel
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2709tl c2709tr (by decide +kernel) c2709tl_closed c2709tr_closed
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 143180677
noncomputable def c2710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4cfc00c0c3030f3cfc
noncomputable def c2710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f0cbc0ec00c0fdcfc4ff1ffc70fd
noncomputable def c2710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2710tl c2710tr
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2710t⟩
theorem c2710tl_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tl.values = true := by
  decide +kernel
theorem c2710tr_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710tr.values = true := by
  decide +kernel
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 1) c2710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2710tl c2710tr (by decide +kernel) c2710tl_closed c2710tr_closed
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 149580677
noncomputable def c2711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f3f303103c7c3c00c0c3030f0cfc
noncomputable def c2711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc32f0380fdcfc4ff1ffc70fd
noncomputable def c2711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2711tl c2711tr
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2711t⟩
theorem c2711tl_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tl.values = true := by
  decide +kernel
theorem c2711tr_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tr.values = true := by
  decide +kernel
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2711tl c2711tr (by decide +kernel) c2711tl_closed c2711tr_closed
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 152780677
noncomputable def c2712tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x46ef89500014a3e2540005e8f895000177c4a040000003281000147c4a056740003895000b1bbe710002d28f9c4000b7a3e710002800058c00000000600e82800018059f2000e7116740000281
noncomputable def c2712tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x166f8de8f8ab3800040301677a528f8f99800060e01674a528f8059c6f4a3e2ace063e394002de947cd000b1bd1f3567c800c7cd2ace01c7284002be377ad000b4a51f340558000382
noncomputable def c2712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23003601821) c2712tl c2712tr
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x7c6f1bd2f4a529463e31bbef47d28f031e00300018000), (unpackWindows 6 3 5 0x167c80ab59d0559c0028000), c2712t⟩
theorem c2712tl_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tl.values = true := by
  decide +kernel
theorem c2712tr_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tr.values = true := by
  decide +kernel
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23003601821) c2712tl c2712tr (by decide +kernel) c2712tl_closed c2712tr_closed
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 155980677
noncomputable def c2713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc7ff1c3c43f1cfc7cfcc0c4c3c00c0c3033f00f1
noncomputable def c2713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00f00e303bc0e30cbc32c3f4032c0c800e
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2713t⟩
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tl.values = true := by
  decide +kernel
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tr.values = true := by
  decide +kernel
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 165580677
noncomputable def c2714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc73f103c7ffcc0c70f1f3f3c3c33f3c3000c0c3030f0ffc
noncomputable def c2714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc03f0fbffdf0cbcfecff7cfd0ff70fdffc40fd33f4ffd
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2714t⟩
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tl.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tr.values = true := by
  decide +kernel
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 168780677
noncomputable def c2715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff10fc73f103c7031f0c70f13ff0cfcf3f3c3000c0c3030f3ffc
noncomputable def c2715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc03f0fbffdf0cbcfecff7cfd0ff70fdf0f40fd33f4ffd
noncomputable def c2715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2715tl c2715tr
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2715t⟩
theorem c2715tl_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tl.values = true := by
  decide +kernel
theorem c2715tr_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tr.values = true := by
  decide +kernel
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2715tl c2715tr (by decide +kernel) c2715tl_closed c2715tr_closed
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 171980677
noncomputable def c2716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4cfc00c0c3030f3cfc
noncomputable def c2716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc32f0f80fdcfc4ff1ffc70fd
noncomputable def c2716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2716tl c2716tr
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2716t⟩
theorem c2716tl_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tl.values = true := by
  decide +kernel
theorem c2716tr_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tr.values = true := by
  decide +kernel
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2716tl c2716tr (by decide +kernel) c2716tl_closed c2716tr_closed
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 175180677
noncomputable def c2717tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4cfc00c0c3030f3cfc
noncomputable def c2717tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc32f0f80fdcfc4ff1ffc70fd
noncomputable def c2717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2717tl c2717tr
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2717t⟩
theorem c2717tl_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tl.values = true := by
  decide +kernel
theorem c2717tr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tr.values = true := by
  decide +kernel
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2717tl c2717tr (by decide +kernel) c2717tl_closed c2717tr_closed
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 181580677
noncomputable def c2718tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4cfc00c0c3030f3cfc
noncomputable def c2718tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc32f0f80fdcfc4ff1ffc70fd
noncomputable def c2718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2718tl c2718tr
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2718t⟩
theorem c2718tl_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tl.values = true := by
  decide +kernel
theorem c2718tr_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718tr.values = true := by
  decide +kernel
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2718tl c2718tr (by decide +kernel) c2718tl_closed c2718tr_closed
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 184780677
noncomputable def c2719tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33f13fc70f1c0c40f10fc7cfc3ff0c3c00c0c3033f3ffc
noncomputable def c2719tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef00fc3efff7c32f3f83fdcff4cfd03f70fdf3f4ffd
noncomputable def c2719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2719tl c2719tr
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2719t⟩
theorem c2719tl_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tl.values = true := by
  decide +kernel
theorem c2719tr_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719tr.values = true := by
  decide +kernel
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2719tl c2719tr (by decide +kernel) c2719tl_closed c2719tr_closed
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 1410388677
noncomputable def c2720tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f4c3c00c0c30c0f3031
noncomputable def c2720tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc03333cff2f0c83f2cfcbff2
noncomputable def c2720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2720tl c2720tr
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2720t⟩
theorem c2720tl_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tl.values = true := by
  decide +kernel
theorem c2720tr_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720tr.values = true := by
  decide +kernel
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2720tl c2720tr (by decide +kernel) c2720tl_closed c2720tr_closed
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 2690388677
noncomputable def c2721tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb03d03f70fdc0c40f100c0c3030f30f1
noncomputable def c2721tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff00fc0f333cff2f3c83f2cfcbff2
noncomputable def c2721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2721tl c2721tr
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2721t⟩
theorem c2721tl_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tl.values = true := by
  decide +kernel
theorem c2721tr_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721tr.values = true := by
  decide +kernel
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2721tl c2721tr (by decide +kernel) c2721tl_closed c2721tr_closed
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 5250388677
noncomputable def c2722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd03c70f103f403100c0c3030f3031
noncomputable def c2722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff00f00f333fff20fcb3f23fc8003
noncomputable def c2722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2722tl c2722tr
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2722t⟩
theorem c2722tl_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722tl.values = true := by
  decide +kernel
theorem c2722tr_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722tr.values = true := by
  decide +kernel
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2722tl c2722tr (by decide +kernel) c2722tl_closed c2722tr_closed
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 7810388677
noncomputable def c2723tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c40fdfcf303103c433cccf0c3c00c0c30f0f0f3c
noncomputable def c2723tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fff2f00fc0f0fcb3f2f0c8cf2f3c8ff2
noncomputable def c2723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2723tl c2723tr
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2723t⟩
theorem c2723tl_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tl.values = true := by
  decide +kernel
theorem c2723tr_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723tr.values = true := by
  decide +kernel
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2723tl c2723tr (by decide +kernel) c2723tl_closed c2723tr_closed
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 11650388677
noncomputable def c2724tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x119ce5fb400452997ed00114ce5fb40045332dd159d0000de54004528cdc100119ccb745674000028102374ce732008de739cc802372a532c000000001803a0a0000600002800058c02374a673200000003281
noncomputable def c2724tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x19cca97cab38072a5f00014cca97c00bd33993f59ee000e4fc00bd29993f002f9ce64fc0558e54a1f0001995100c000528c8172ace000100cab3806fba200014cbee88000672fba20001464100c002ca9462f
noncomputable def c2724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232386) c2724tl c2724tr
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x19ce699cd29995283953399533200e54a300018000), (unpackWindows 6 3 5 0x55ace80010559c0028000), c2724t⟩
theorem c2724tl_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tl.values = true := by
  decide +kernel
theorem c2724tr_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724tr.values = true := by
  decide +kernel
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 2) c2724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232386) c2724tl c2724tr (by decide +kernel) c2724tl_closed c2724tr_closed
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 14210388677
noncomputable def c2725tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f40f1c3c7c3c00c0c3030f3031
noncomputable def c2725tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc0333fcff2f0c83f2cfcbff2
noncomputable def c2725t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2725tl c2725tr
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2725t⟩
theorem c2725tl_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tl.values = true := by
  decide +kernel
theorem c2725tr_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725tr.values = true := by
  decide +kernel
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2725tl c2725tr (by decide +kernel) c2725tl_closed c2725tr_closed
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 18050388677
noncomputable def c2726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3030f00f1
noncomputable def c2726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffff20fcb3f23fcbc03
noncomputable def c2726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2726tl c2726tr
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2726t⟩
theorem c2726tl_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tl.values = true := by
  decide +kernel
theorem c2726tr_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726tr.values = true := by
  decide +kernel
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2726tl c2726tr (by decide +kernel) c2726tl_closed c2726tr_closed
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 24450388677
noncomputable def c2727tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f2cfcb3fdc3f43fdf0c80f1c3c4c3c00c0c30c0c40fd
noncomputable def c2727tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffcfc3ff0c3c3ffcbc03cf0ccff
noncomputable def c2727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2727tl c2727tr
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2727t⟩
theorem c2727tl_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tl.values = true := by
  decide +kernel
theorem c2727tr_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727tr.values = true := by
  decide +kernel
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2727tl c2727tr (by decide +kernel) c2727tl_closed c2727tr_closed
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 130396677
noncomputable def c2728t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f0ffc30f0fc32f00f3c303f40f1c3c4c3c00c0c30c0c70fd
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2728t⟩
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  decide +kernel
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 450292677
noncomputable def c2729t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fc0d30cbc32f0f00f100c003c30f0c0d
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2729t⟩
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 1) c2729t.values = true := by
  decide +kernel
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 456708677
noncomputable def c2730tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x300c4303c0f0f03ff00cfc333f0cffc03cf00c3c330f0cccc00030cc0c33c30cfcc33cf0
noncomputable def c2730tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33334ff0d303340f0d0cc34f30d0fc340c0d00034f00d33cc4033130cc40f31003c4fc0d
noncomputable def c2730tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52273) c2730tll c2730tlr
noncomputable def c2730trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xc00c0c0e0f038ff3203cc83f320c0383332030c8fc32000c8c3cd03f34cfcd3c0c8f332
noncomputable def c2730trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff0c3fc33ff0cf3c3ff30c33c3fcf0ff0c3ffc0cf0c3fcc0c3c03ff00c33030fc0cfcc3
noncomputable def c2730tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c2730trl c2730trr
noncomputable def c2730t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2730tl c2730tr
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c2730t⟩
theorem c2730tll_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730tll.values = true := by
  decide +kernel
theorem c2730tlr_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730tlr.values = true := by
  decide +kernel
theorem c2730tl_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52273) c2730tll c2730tlr (by decide +kernel) c2730tll_closed c2730tlr_closed
theorem c2730trl_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730trl.values = true := by
  decide +kernel
theorem c2730trr_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730trr.values = true := by
  decide +kernel
theorem c2730tr_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c2730trl c2730trr (by decide +kernel) c2730trl_closed c2730trr_closed
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 2) c2730t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2730tl c2730tr (by decide +kernel) c2730tl_closed c2730tr_closed
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 469508677
noncomputable def c2731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ef00c00e30cbc3230380f13034c3c00c003cf0f3c0d
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2731t⟩
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  decide +kernel
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 488708677
noncomputable def c2732tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30340f133c7cf1f0f0c3100c3c3030f3c31
noncomputable def c2732tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c33e3cfbf3e00f8c3e3337ccdf0cbc3e
noncomputable def c2732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2732tl c2732tr
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2732t⟩
theorem c2732tl_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tl.values = true := by
  decide +kernel
theorem c2732tr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tr.values = true := by
  decide +kernel
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2732tl c2732tr (by decide +kernel) c2732tl_closed c2732tr_closed
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 501508677
noncomputable def c2733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0330fbc3ef0c8c0df03403e03c4cfcf3f0c3c00c00f003f03f1
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2733t⟩
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733t.values = true := by
  decide +kernel
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 504708677
noncomputable def c2734tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x323c0c8f30d3f034030d00334000d3c0343c3c000c0303c003c40c0d
noncomputable def c2734tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30c3fc30c33030f00ffc03fcc0c3c3e0c00cf3323f0c803320c0fbf003
noncomputable def c2734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3122) c2734tl c2734tr
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0xf0c0), c2734t⟩
theorem c2734tl_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734tl.values = true := by
  decide +kernel
theorem c2734tr_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734tr.values = true := by
  decide +kernel
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 2) c2734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3122) c2734tl c2734tr (by decide +kernel) c2734tl_closed c2734tr_closed
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 1730316677
noncomputable def c2735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0ff00fc0df0c800ff3c40f133c4c3c00c3030f0f0c0d
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2735t⟩
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  decide +kernel
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 3010316677
noncomputable def c2736tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf3c333f00fcc33f30cc3c33c300ccc33030000c030300f0c33330
noncomputable def c2736tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3034fc0d33cc400f13c0340c31330c400310c0f03c3c300c4c331
noncomputable def c2736tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212976) c2736tll c2736tlr
noncomputable def c2736trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc800033c0c8fc323ccc8cccd30f34c0cd3fc3400cd03334cfcd
noncomputable def c2736trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc03c3c0fff30ff3c3fff0c3f03ffc0c3303ff00c0303fcc0ff0c3
noncomputable def c2736tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c2736trl c2736trr
noncomputable def c2736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62221) c2736tl c2736tr
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c2736t⟩
theorem c2736tll_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736tll.values = true := by
  decide +kernel
theorem c2736tlr_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736tlr.values = true := by
  decide +kernel
theorem c2736tl_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212976) c2736tll c2736tlr (by decide +kernel) c2736tll_closed c2736tlr_closed
theorem c2736trl_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736trl.values = true := by
  decide +kernel
theorem c2736trr_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736trr.values = true := by
  decide +kernel
theorem c2736tr_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c2736trl c2736trr (by decide +kernel) c2736trl_closed c2736trr_closed
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 2) c2736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62221) c2736tl c2736tr (by decide +kernel) c2736tl_closed c2736tr_closed
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 4290316677
noncomputable def c2737tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1c3c4c3100c7031f0c7f3030f3c3000c0c303cc0f3c
noncomputable def c2737tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33403203370cd333730d3c37c0dc034c0d0c37f0d
noncomputable def c2737tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2737tll c2737tlr
noncomputable def c2737trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf00c303000f003300c0f2c3cb332f0c8332fccbcf2
noncomputable def c2737trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff03c30fcc3c00fc03ccc33c0ff03f30cc0f
noncomputable def c2737tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c2737trl c2737trr
noncomputable def c2737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2737tl c2737tr
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 4 2 2 0xf3c0), c2737t⟩
theorem c2737tll_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tll.values = true := by
  decide +kernel
theorem c2737tlr_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tlr.values = true := by
  decide +kernel
theorem c2737tl_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2737tll c2737tlr (by decide +kernel) c2737tll_closed c2737tlr_closed
theorem c2737trl_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737trl.values = true := by
  decide +kernel
theorem c2737trr_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737trr.values = true := by
  decide +kernel
theorem c2737tr_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c2737trl c2737trr (by decide +kernel) c2737trl_closed c2737trr_closed
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2737tl c2737tr (by decide +kernel) c2737tl_closed c2737tr_closed
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 8130316677
noncomputable def c2738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc0330cbc32003c0f13034c3c00c003cf0f3c0d
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2738t⟩
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  decide +kernel
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 15810316677
noncomputable def c2739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30340f133c7cf1f0f0c3100c3c3030f3c31
noncomputable def c2739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffc3f0cfcf3ff00c03f3337ccdf0c8c3f
noncomputable def c2739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c2739tl c2739tr
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2739t⟩
theorem c2739tl_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tl.values = true := by
  decide +kernel
theorem c2739tr_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tr.values = true := by
  decide +kernel
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c2739tl c2739tr (by decide +kernel) c2739tl_closed c2739tr_closed
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 17090316677
noncomputable def c2740t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3ff0ffc32f00c03f3037c0d00c0c3c03c4c32
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2740t⟩
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740t.values = true := by
  decide +kernel
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 22210316677
noncomputable def c2741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcd3334f0d3037c0dfc34f3c00c4f3000c0c3030f00f1
noncomputable def c2741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcffc3f00fcc3f0cfc303fc0fcf2f0cbf32f00fcc3
noncomputable def c2741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2741tl c2741tr
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2741t⟩
theorem c2741tl_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tl.values = true := by
  decide +kernel
theorem c2741tr_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tr.values = true := by
  decide +kernel
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2741tl c2741tr (by decide +kernel) c2741tl_closed c2741tr_closed
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 453572677
noncomputable def c2742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc0ef03bc3df3c4c3df0c80f133f3cfcf0f0030c0c0c3c03f0cf1
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2742t⟩
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 1) c2742t.values = true := by
  decide +kernel
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 456772677
noncomputable def c2743tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ff0ffc0c3cf3c03f000c0c3033c33f0
noncomputable def c2743tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1fff303103c73fc33f3cfc0ff0ffc
noncomputable def c2743tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12540) c2743tll c2743tlr
noncomputable def c2743trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff40fdc3f43fdc0f4c3dcfc4ff1ffc7c3d
noncomputable def c2743trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f338fceff3bc0efff7c323038cce
noncomputable def c2743tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2743trl c2743trr
noncomputable def c2743t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2743tl c2743tr
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2743t⟩
theorem c2743tll_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tll.values = true := by
  decide +kernel
theorem c2743tlr_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tlr.values = true := by
  decide +kernel
theorem c2743tl_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12540) c2743tll c2743tlr (by decide +kernel) c2743tll_closed c2743tlr_closed
theorem c2743trl_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743trl.values = true := by
  decide +kernel
theorem c2743trr_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743trr.values = true := by
  decide +kernel
theorem c2743tr_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2743trl c2743trr (by decide +kernel) c2743trl_closed c2743trr_closed
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2743tl c2743tr (by decide +kernel) c2743tl_closed c2743tr_closed
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 459972677
noncomputable def c2744tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f30fc3fc3ff030f3cf00fc30f000c00f033c33f0
noncomputable def c2744tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc70f10fc73f13ff3ffcf3f03fccff00f1
noncomputable def c2744tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2744tll c2744tlr
noncomputable def c2744trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3b00e00cb032f0cb3fd3ff7c3dc0f4c3d0ff7ffd
noncomputable def c2744trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03f00f3ce3f3bfce333bccef0380cec3383ce
noncomputable def c2744tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2744trl c2744trr
noncomputable def c2744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 61) c2744tl c2744tr
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2744t⟩
theorem c2744tll_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tll.values = true := by
  decide +kernel
theorem c2744tlr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tlr.values = true := by
  decide +kernel
theorem c2744tl_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2744tll c2744tlr (by decide +kernel) c2744tll_closed c2744tlr_closed
theorem c2744trl_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744trl.values = true := by
  decide +kernel
theorem c2744trr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744trr.values = true := by
  decide +kernel
theorem c2744tr_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2744trl c2744trr (by decide +kernel) c2744trl_closed c2744trr_closed
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 61) c2744tl c2744tr (by decide +kernel) c2744tl_closed c2744tr_closed
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 469572677
noncomputable def c2745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03303bc0e30c8c3df0f7c32f3f00fc33f0c3c00c003cf0f00f1
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2745t⟩
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745t.values = true := by
  decide +kernel
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 472772677
noncomputable def c2746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03303bc0ef0f403d30f7c3203c4cfcf3f0c3c00c00f003f03f1
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2746t⟩
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746t.values = true := by
  decide +kernel
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 475972677
noncomputable def c2747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3df3f00f10fc40fc00c00f030f0cfc
noncomputable def c2747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fc0e300c00ef0f4032f0c8c0e
noncomputable def c2747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2747tl c2747tr
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2747t⟩
theorem c2747tl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tl.values = true := by
  decide +kernel
theorem c2747tr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tr.values = true := by
  decide +kernel
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2747tl c2747tr (by decide +kernel) c2747tl_closed c2747tr_closed
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 485572677
noncomputable def c2748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcf0f00fc00c3c3030f0cfc
noncomputable def c2748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fc3e33fbcfef3f7c3230f7c3d33f4c3e
noncomputable def c2748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2748tl c2748tr
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2748t⟩
theorem c2748tl_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tl.values = true := by
  decide +kernel
theorem c2748tr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tr.values = true := by
  decide +kernel
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2748tl c2748tr (by decide +kernel) c2748tl_closed c2748tr_closed
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 488772677
noncomputable def c2749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c43fc3ff3ffc03f0cfc00c3c3030f3cfc
noncomputable def c2749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fc3e33fbcfef3f7c3230f7c3d33f4c3e
noncomputable def c2749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2749tl c2749tr
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2749t⟩
theorem c2749tl_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tl.values = true := by
  decide +kernel
theorem c2749tr_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tr.values = true := by
  decide +kernel
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2749tl c2749tr (by decide +kernel) c2749tl_closed c2749tr_closed
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 491972677
noncomputable def c2750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f0f7c3230fbcfc03c40fc00c0c3c33f0c3d
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2750t⟩
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750t.values = true := by
  decide +kernel
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 495172677
noncomputable def c2751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f0f7c3230fbcfc03c40fc00c0c3c33f0c3d
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2751t⟩
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751t.values = true := by
  decide +kernel
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 501572677
noncomputable def c2752t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f0f7c3230fbcfc03c40fc00c0c3c33f0c3d
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2752t⟩
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  decide +kernel
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 504772677
noncomputable def c2753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f40f13ff3ffc0fc4cfcf3f0c3c00c03f003f03fc
noncomputable def c2753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffef00fcfef0f8cfe3ffbffdf0c83fd33f7cfd3ff4c3e
noncomputable def c2753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2753tl c2753tr
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2753t⟩
theorem c2753tl_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tl.values = true := by
  decide +kernel
theorem c2753tr_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753tr.values = true := by
  decide +kernel
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2753tl c2753tr (by decide +kernel) c2753tl_closed c2753tr_closed
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 453580677
noncomputable def c2754tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fcc3f0cfcf3f0c3c00c3030c0f3c3c
noncomputable def c2754tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff10fc73f13fc4cf1fff00f1c3c7cf1
noncomputable def c2754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2754tll c2754tlr
noncomputable def c2754trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfdf0f40fdc3f7cfd
noncomputable def c2754trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff38ccef0c8c0ef03bcce
noncomputable def c2754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2754trl c2754trr
noncomputable def c2754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2754tl c2754tr
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2754t⟩
theorem c2754tll_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tll.values = true := by
  decide +kernel
theorem c2754tlr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tlr.values = true := by
  decide +kernel
theorem c2754tl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2754tll c2754tlr (by decide +kernel) c2754tll_closed c2754tlr_closed
theorem c2754trl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754trl.values = true := by
  decide +kernel
theorem c2754trr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754trr.values = true := by
  decide +kernel
theorem c2754tr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2754trl c2754trr (by decide +kernel) c2754trl_closed c2754trr_closed
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2754tl c2754tr (by decide +kernel) c2754tl_closed c2754tr_closed
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 456780677
noncomputable def c2755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fc43f1cfc4cf103c70f1f3c7ffcf3f0ffcf0f003030c0c3c33f3031
noncomputable def c2755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00fcceff3bc323ff7ffdf0383fd33f7cfd03f703d30f7c3dc3f73fd
noncomputable def c2755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2755tl c2755tr
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2755t⟩
theorem c2755tl_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tl.values = true := by
  decide +kernel
theorem c2755tr_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tr.values = true := by
  decide +kernel
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2755tl c2755tr (by decide +kernel) c2755tl_closed c2755tr_closed
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 459980677
noncomputable def c2756tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c7ffc03c70f133f3cfc00c0c3cf0f0ffc
noncomputable def c2756tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc0f4c3df0f7ff10fc73f13fc403d
noncomputable def c2756tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c2756tll c2756tlr
noncomputable def c2756trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x38032c0cbc32cff4ffd33f7cfd0ff7ffd
noncomputable def c2756trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03cf3bfce300fccef0380cec3383ce
noncomputable def c2756tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2756trl c2756trr
noncomputable def c2756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c2756tl c2756tr
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2756t⟩
theorem c2756tll_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tll.values = true := by
  decide +kernel
theorem c2756tlr_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tlr.values = true := by
  decide +kernel
theorem c2756tl_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c2756tll c2756tlr (by decide +kernel) c2756tll_closed c2756tlr_closed
theorem c2756trl_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756trl.values = true := by
  decide +kernel
theorem c2756trr_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756trr.values = true := by
  decide +kernel
theorem c2756tr_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2756trl c2756trr (by decide +kernel) c2756trl_closed c2756trr_closed
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c2756tl c2756tr (by decide +kernel) c2756tl_closed c2756tr_closed
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 472780677
noncomputable def c2757tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3f4333d3ccf43c3d0c0f4f03d3f0f403f10cff000f10c3f000300c0f03c3c0f3f00ff1
noncomputable def c2757tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff30ff303fc30ff0033c338fcceff00cfc0e3ccc8f00e3c0c80cfd0f3f403fd3f0c8f30e
noncomputable def c2757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2757tl c2757tr
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c2757t⟩
theorem c2757tl_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757tl.values = true := by
  decide +kernel
theorem c2757tr_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757tr.values = true := by
  decide +kernel
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2757tl c2757tr (by decide +kernel) c2757tl_closed c2757tr_closed
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 475980677
noncomputable def c2758tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff400320c3f4fc3d3ccf43cfd000f400f103fc43c3c000c0303c0cff0f03d
noncomputable def c2758tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0c3ff30ffc03fc00c3c03fcc0cf0ce3f3380c0e3f0c8f3320cc383003
noncomputable def c2758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2758tl c2758tr
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c2758t⟩
theorem c2758tl_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758tl.values = true := by
  decide +kernel
theorem c2758tr_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758tr.values = true := by
  decide +kernel
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 2) c2758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2758tl c2758tr (by decide +kernel) c2758tl_closed c2758tr_closed
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 485580677
noncomputable def c2759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130f4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c2759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef00fc32f0fbcfe0ff4ffd03f4cfdf3f7ffd
noncomputable def c2759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2759tl c2759tr
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2759t⟩
theorem c2759tl_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tl.values = true := by
  decide +kernel
theorem c2759tr_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tr.values = true := by
  decide +kernel
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2759tl c2759tr (by decide +kernel) c2759tl_closed c2759tr_closed
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 488780677
noncomputable def c2760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f10fc4c3d33f0ffc00c3c3030f3c31
noncomputable def c2760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fc3ef3fbffe3ff7ffd33f7cfd0ff7c32
noncomputable def c2760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2760tl c2760tr
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2760t⟩
theorem c2760tl_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tl.values = true := by
  decide +kernel
theorem c2760tr_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tr.values = true := by
  decide +kernel
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2760tl c2760tr (by decide +kernel) c2760tl_closed c2760tr_closed
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 491980677
noncomputable def c2761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0fc4c3df0f4ffc00c0c3c33f00f1
noncomputable def c2761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f0fbcfefffbffdf3f43fd3ff7c32
noncomputable def c2761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2761tl c2761tr
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2761t⟩
theorem c2761tl_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tl.values = true := by
  decide +kernel
theorem c2761tr_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tr.values = true := by
  decide +kernel
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2761tl c2761tr (by decide +kernel) c2761tl_closed c2761tr_closed
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 501580677
noncomputable def c2762tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f40f10fc4c3df3f0ffc00c0c3c33f3ffc
noncomputable def c2762tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fc3ef3fbffe3ff7ffd33f7cfd0ff7c32
noncomputable def c2762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c2762tl c2762tr
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2762t⟩
theorem c2762tl_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762tl.values = true := by
  decide +kernel
theorem c2762tr_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762tr.values = true := by
  decide +kernel
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c2762tl c2762tr (by decide +kernel) c2762tl_closed c2762tr_closed
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 504780677
noncomputable def c2763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd0fc4c3df0f4ffc00c0c3c33f00f1
noncomputable def c2763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f0fbcfefffbffdf3f43fd3ff7c32
noncomputable def c2763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2763tl c2763tr
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2763t⟩
theorem c2763tl_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tl.values = true := by
  decide +kernel
theorem c2763tr_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tr.values = true := by
  decide +kernel
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2763tl c2763tr (by decide +kernel) c2763tl_closed c2763tr_closed
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 453588677
noncomputable def c2764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03333bcce0338c32f0cb0ce30f40f1c3c703c00c003c30f3c3d
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2764t⟩
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  decide +kernel
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 485588677
noncomputable def c2765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfef00fc3203f8cfe03c4c3d00c0c3cf0f3c3d
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2765t⟩
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765t.values = true := by
  decide +kernel
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 488788677
noncomputable def c2766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00c0fe33fbcfe30f7c3d00c0c3c03c7c32
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2766t⟩
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  decide +kernel
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 491988677
noncomputable def c2767t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc03f0f80fe33fbc3df0c80f100c0c3c30f4c3e
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2767t⟩
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767t.values = true := by
  decide +kernel
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 501588677
noncomputable def c2768tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f133f3cfc00c03f030f03fc
noncomputable def c2768tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f3f8ffefff80fef0f7c32f0f8cfe
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2768t⟩
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tl.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768tr.values = true := by
  decide +kernel
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 1730396677
noncomputable def c2769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccff00cc32f0c80cf30f40f1c3c703c00c003c30f3c3d
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2769t⟩
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  decide +kernel
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 8130396677
noncomputable def c2770tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cf7f3d03c4c3df0f433c3cf0c3c00c0330f0f3f3c
noncomputable def c2770tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc0ffc3c0cff00ff03fcc8cf2f3cbcc3
noncomputable def c2770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2770tl c2770tr
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2770t⟩
theorem c2770tl_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tl.values = true := by
  decide +kernel
theorem c2770tr_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770tr.values = true := by
  decide +kernel
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2770tl c2770tr (by decide +kernel) c2770tl_closed c2770tr_closed
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 14530396677
noncomputable def c2771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc32f00c0ff03c4c3d00c0c3cf0f3c3d
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2771t⟩
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771t.values = true := by
  decide +kernel
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 22210396677
noncomputable def c2772t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc30c3fcf03200ff40ffdfc00c0f31003c43ff0000c033f00c0f0f03d
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2772t⟩
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772t.values = true := by
  decide +kernel
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 520708677
noncomputable def c2773tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc80cdc337c32c0c40f100c0c3030f30f1
noncomputable def c2773tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf30ff0ef00ccc30c3b30efcc8c0ef038f0e
noncomputable def c2773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2773tl c2773tr
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2773t⟩
theorem c2773tl_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tl.values = true := by
  decide +kernel
theorem c2773tr_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773tr.values = true := by
  decide +kernel
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2773tl c2773tr (by decide +kernel) c2773tl_closed c2773tr_closed
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 520716677
noncomputable def c2774tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcffc333f00ffc330f0000c330300c3c033f0
noncomputable def c2774tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf033400f1303340f31f00c4033130cc4cf31
noncomputable def c2774tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c2774tll c2774tlr
noncomputable def c2774tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fc0c0f030fc0c33030f03bf0033cc0cf00e3c0c80c3233f34c3cdf0f340fcdf3f340c0e
noncomputable def c2774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c2774tl c2774tr
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0xf0fc300), c2774t⟩
theorem c2774tll_closed : every (GhostNGram.checkLocal c2774M c2774S 2) c2774tll.values = true := by
  decide +kernel
theorem c2774tlr_closed : every (GhostNGram.checkLocal c2774M c2774S 2) c2774tlr.values = true := by
  decide +kernel
theorem c2774tl_closed : every (GhostNGram.checkLocal c2774M c2774S 2) c2774tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c2774tll c2774tlr (by decide +kernel) c2774tll_closed c2774tlr_closed
theorem c2774tr_closed : every (GhostNGram.checkLocal c2774M c2774S 2) c2774tr.values = true := by
  decide +kernel
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 2) c2774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c2774tl c2774tr (by decide +kernel) c2774tl_closed c2774tr_closed
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 520772677
noncomputable def c2775tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3ccfc0ff0ffc3cf000c0c3033c03f0
noncomputable def c2775tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4ffcf3f03fccff3ffc
noncomputable def c2775tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2775tll c2775tlr
noncomputable def c2775trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3f43fdcff703dcfc4ff1ffc40fd
noncomputable def c2775trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cfceff38ccef0c8c0ef03bcce
noncomputable def c2775tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2775trl c2775trr
noncomputable def c2775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2775tl c2775tr
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2775t⟩
theorem c2775tll_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tll.values = true := by
  decide +kernel
theorem c2775tlr_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tlr.values = true := by
  decide +kernel
theorem c2775tl_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2775tll c2775tlr (by decide +kernel) c2775tll_closed c2775tlr_closed
theorem c2775trl_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775trl.values = true := by
  decide +kernel
theorem c2775trr_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775trr.values = true := by
  decide +kernel
theorem c2775tr_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2775trl c2775trr (by decide +kernel) c2775trl_closed c2775trr_closed
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 1) c2775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2775tl c2775tr (by decide +kernel) c2775tl_closed c2775tr_closed
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 520780677
noncomputable def c2776tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f1c0c40f1c3c4cfc00c0c3030f3cfc
noncomputable def c2776tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cc0ef03b0fd3fc7ff103f7c32
noncomputable def c2776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13297) c2776tl c2776tr
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2776t⟩
theorem c2776tl_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776tl.values = true := by
  decide +kernel
theorem c2776tr_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776tr.values = true := by
  decide +kernel
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13297) c2776tl c2776tr (by decide +kernel) c2776tl_closed c2776tr_closed
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 520796677
noncomputable def c2777tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4cfc00c0c3030f0ffc
noncomputable def c2777tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccbc320ccb0fdcfc703d03f73fd
noncomputable def c2777tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2777tll c2777tlr
noncomputable def c2777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff0f3c33f0fcc3f00ccc30f0fcce3c3bf0e0c3bf32303bc0ecc3bfce
noncomputable def c2777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2777tl c2777tr
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2777t⟩
theorem c2777tll_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tll.values = true := by
  decide +kernel
theorem c2777tlr_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tlr.values = true := by
  decide +kernel
theorem c2777tl_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2777tll c2777tlr (by decide +kernel) c2777tll_closed c2777tlr_closed
theorem c2777tr_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tr.values = true := by
  decide +kernel
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2777tl c2777tr (by decide +kernel) c2777tl_closed c2777tr_closed
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 533444677
noncomputable def c2778t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fc32303bc0ef0f00f100c003c30f0c32
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2778t⟩
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 1) c2778t.values = true := by
  decide +kernel
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 536692677
noncomputable def c2779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ef00fc32f034c3230380f10034c3c00c003cf0f0c0d
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2779t⟩
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 1) c2779t.values = true := by
  decide +kernel
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 536772677
noncomputable def c2780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c03303bc0ef0f403d30f7c3203c4cfcf3f0c3c00c00f003f03f1
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2780t⟩
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 1) c2780t.values = true := by
  decide +kernel
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 536780677
noncomputable def c2781t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc00c00fd3c0c8f00e003c403f1000c0303c0c3f0303d
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0xf0c0), c2781t⟩
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781t.values = true := by
  decide +kernel
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 8223044677
noncomputable def c2782t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc03303bc0e003c0f130c8c3c00c003cf0f3c32
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2782t⟩
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 1) c2782t.values = true := by
  decide +kernel
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 21023044677
noncomputable def c2783t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3ff03bc32303bc0303c4cfcf3f0c3c00c00f003f03f1
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2783t⟩
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 1) c2783t.values = true := by
  decide +kernel
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 549572677
noncomputable def c2784t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00ccfef3f8c3ef3f7c32f0f80f13ff3ffcf0f0030f0c0c3c0ff0cfd
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2784t⟩
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 1) c2784t.values = true := by
  decide +kernel
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 549580677
noncomputable def c2785tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f1f0f0cfc00c3c3030f3cfc
noncomputable def c2785tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fc3ef3fbffefff7c32f3f43fd3ff4c3e
noncomputable def c2785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2785tl c2785tr
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2785t⟩
theorem c2785tl_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tl.values = true := by
  decide +kernel
theorem c2785tr_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785tr.values = true := by
  decide +kernel
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 1) c2785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2785tl c2785tr (by decide +kernel) c2785tl_closed c2785tr_closed
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 549588677
noncomputable def c2786t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c033ffbffef0fbc3230f83fe33f7cfc03c4c3c00c3c3033f3cfd
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2786t⟩
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 1) c2786t.values = true := by
  decide +kernel
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
noncomputable def c2787M : Machine 4 := unpackMachine4 552708677
noncomputable def c2787tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7c3c00c3c3030f3c31
noncomputable def c2787tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00cf3efcfbc3ef337c3230f833e
noncomputable def c2787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2787tl c2787tr
noncomputable def c2787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2787t⟩
theorem c2787tl_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tl.values = true := by
  decide +kernel
theorem c2787tr_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787tr.values = true := by
  decide +kernel
theorem c2787t_closed : every (GhostNGram.checkLocal c2787M c2787S 1) c2787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2787tl c2787tr (by decide +kernel) c2787tl_closed c2787tr_closed
noncomputable def c2787 : VerifiedNonhalting4 := ⟨c2787M,
  GhostNGram.check_neverHalts c2787M c2787S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2787t_closed)⟩
noncomputable def c2788M : Machine 4 := unpackMachine4 552772677
noncomputable def c2788tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c3030f3cfc
noncomputable def c2788tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f0f8cfef3fbc32f0f4cfdf3f4c3e
noncomputable def c2788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c2788tl c2788tr
noncomputable def c2788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2788t⟩
theorem c2788tl_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788tl.values = true := by
  decide +kernel
theorem c2788tr_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788tr.values = true := by
  decide +kernel
theorem c2788t_closed : every (GhostNGram.checkLocal c2788M c2788S 1) c2788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c2788tl c2788tr (by decide +kernel) c2788tl_closed c2788tr_closed
noncomputable def c2788 : VerifiedNonhalting4 := ⟨c2788M,
  GhostNGram.check_neverHalts c2788M c2788S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2788t_closed)⟩
noncomputable def c2789M : Machine 4 := unpackMachine4 552780677
noncomputable def c2789tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f40f10fc7c3d33f0ffc00c3c3030f3c31
noncomputable def c2789tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03f0fbcfefffbc320ff4ffdfff4c3e
noncomputable def c2789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2789tl c2789tr
noncomputable def c2789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2789t⟩
theorem c2789tl_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tl.values = true := by
  decide +kernel
theorem c2789tr_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789tr.values = true := by
  decide +kernel
theorem c2789t_closed : every (GhostNGram.checkLocal c2789M c2789S 1) c2789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2789tl c2789tr (by decide +kernel) c2789tl_closed c2789tr_closed
noncomputable def c2789 : VerifiedNonhalting4 := ⟨c2789M,
  GhostNGram.check_neverHalts c2789M c2789S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2789t_closed)⟩
noncomputable def c2790M : Machine 4 := unpackMachine4 552788677
noncomputable def c2790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfffbc030ff8c3ef0f8ffef3f40f133f4c3c00c3c30f0c7c32
noncomputable def c2790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2790t⟩
theorem c2790t_closed : every (GhostNGram.checkLocal c2790M c2790S 1) c2790t.values = true := by
  decide +kernel
noncomputable def c2790 : VerifiedNonhalting4 := ⟨c2790M,
  GhostNGram.check_neverHalts c2790M c2790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2790t_closed)⟩
noncomputable def c2791M : Machine 4 := unpackMachine4 565444677
noncomputable def c2791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00fc3230fbc3e33f3cfc00c0c3c03f00f1
noncomputable def c2791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2791t⟩
theorem c2791t_closed : every (GhostNGram.checkLocal c2791M c2791S 1) c2791t.values = true := by
  decide +kernel
noncomputable def c2791 : VerifiedNonhalting4 := ⟨c2791M,
  GhostNGram.check_neverHalts c2791M c2791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2791t_closed)⟩
noncomputable def c2792M : Machine 4 := unpackMachine4 568772677
noncomputable def c2792tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfd33f7ffc03c43f133f03fc00c03f030f0ffc
noncomputable def c2792tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffef00ccfef3f8ffef0c8c3e0ff4ffdfff7c3e
noncomputable def c2792t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2792tl c2792tr
noncomputable def c2792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2792t⟩
theorem c2792tl_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tl.values = true := by
  decide +kernel
theorem c2792tr_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792tr.values = true := by
  decide +kernel
theorem c2792t_closed : every (GhostNGram.checkLocal c2792M c2792S 1) c2792t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2792tl c2792tr (by decide +kernel) c2792tl_closed c2792tr_closed
noncomputable def c2792 : VerifiedNonhalting4 := ⟨c2792M,
  GhostNGram.check_neverHalts c2792M c2792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2792t_closed)⟩
noncomputable def c2793M : Machine 4 := unpackMachine4 568780677
noncomputable def c2793tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd0fc40fd33f4ffc00c0c3c33f00f1
noncomputable def c2793tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00fcfefff8c3e3ff7ffdf0cbc3e
noncomputable def c2793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c2793tl c2793tr
noncomputable def c2793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2793t⟩
theorem c2793tl_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tl.values = true := by
  decide +kernel
theorem c2793tr_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793tr.values = true := by
  decide +kernel
theorem c2793t_closed : every (GhostNGram.checkLocal c2793M c2793S 1) c2793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c2793tl c2793tr (by decide +kernel) c2793tl_closed c2793tr_closed
noncomputable def c2793 : VerifiedNonhalting4 := ⟨c2793M,
  GhostNGram.check_neverHalts c2793M c2793S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2793t_closed)⟩
noncomputable def c2794M : Machine 4 := unpackMachine4 568788677
noncomputable def c2794tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff40ff10c3f43ffc000c0303c0cff000f1
noncomputable def c2794tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00c0ffe3fff803fe3c0c8f03e3c3f8f3fe
noncomputable def c2794t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c2794tl c2794tr
noncomputable def c2794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2794t⟩
theorem c2794tl_closed : every (GhostNGram.checkLocal c2794M c2794S 2) c2794tl.values = true := by
  decide +kernel
theorem c2794tr_closed : every (GhostNGram.checkLocal c2794M c2794S 2) c2794tr.values = true := by
  decide +kernel
theorem c2794t_closed : every (GhostNGram.checkLocal c2794M c2794S 2) c2794t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c2794tl c2794tr (by decide +kernel) c2794tl_closed c2794tr_closed
noncomputable def c2794 : VerifiedNonhalting4 := ⟨c2794M,
  GhostNGram.check_neverHalts c2794M c2794S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2794t_closed)⟩
noncomputable def c2795M : Machine 4 := unpackMachine4 14651844677
noncomputable def c2795tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e03c7c320fcbcfc00c0c3cf0f3ffc
noncomputable def c2795tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffffffbc0333fc3fe03f8cfef3f8ffe
noncomputable def c2795t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2795tl c2795tr
noncomputable def c2795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2795t⟩
theorem c2795tl_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795tl.values = true := by
  decide +kernel
theorem c2795tr_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795tr.values = true := by
  decide +kernel
theorem c2795t_closed : every (GhostNGram.checkLocal c2795M c2795S 1) c2795t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2795tl c2795tr (by decide +kernel) c2795tl_closed c2795tr_closed
noncomputable def c2795 : VerifiedNonhalting4 := ⟨c2795M,
  GhostNGram.check_neverHalts c2795M c2795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2795t_closed)⟩
noncomputable def c2796M : Machine 4 := unpackMachine4 8255044677
noncomputable def c2796tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33cbcf203c7c32fcc833c3cf0c3c00c0330f0f3f3c
noncomputable def c2796tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33fc0ffc3c0cff00ff03f0f8f3efcfbcc3
noncomputable def c2796t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2796tl c2796tr
noncomputable def c2796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2796t⟩
theorem c2796tl_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tl.values = true := by
  decide +kernel
theorem c2796tr_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796tr.values = true := by
  decide +kernel
theorem c2796t_closed : every (GhostNGram.checkLocal c2796M c2796S 1) c2796t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2796tl c2796tr (by decide +kernel) c2796tl_closed c2796tr_closed
noncomputable def c2796 : VerifiedNonhalting4 := ⟨c2796M,
  GhostNGram.check_neverHalts c2796M c2796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2796t_closed)⟩
noncomputable def c2797M : Machine 4 := unpackMachine4 14655044677
noncomputable def c2797t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3ef00c0ff03c7c3200c0c3cf0f0c3e
noncomputable def c2797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2797t⟩
theorem c2797t_closed : every (GhostNGram.checkLocal c2797M c2797S 1) c2797t.values = true := by
  decide +kernel
noncomputable def c2797 : VerifiedNonhalting4 := ⟨c2797M,
  GhostNGram.check_neverHalts c2797M c2797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2797t_closed)⟩
noncomputable def c2798M : Machine 4 := unpackMachine4 21055044677
noncomputable def c2798tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3230fbffc03c43f133f03fc00c03f030f0ffc
noncomputable def c2798tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3fffffbc0333fbcfe3ff80ff
noncomputable def c2798t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2798tl c2798tr
noncomputable def c2798S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2798t⟩
theorem c2798tl_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tl.values = true := by
  decide +kernel
theorem c2798tr_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798tr.values = true := by
  decide +kernel
theorem c2798t_closed : every (GhostNGram.checkLocal c2798M c2798S 1) c2798t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2798tl c2798tr (by decide +kernel) c2798tl_closed c2798tr_closed
noncomputable def c2798 : VerifiedNonhalting4 := ⟨c2798M,
  GhostNGram.check_neverHalts c2798M c2798S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2798t_closed)⟩
noncomputable def c2799M : Machine 4 := unpackMachine4 3138292677
noncomputable def c2799tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cf3303c00cf3f330000c330303ccc0303c
noncomputable def c2799tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0337c0f1f33c7c031cccf0f33cfccf000f1
noncomputable def c2799tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13116) c2799tll c2799tlr
noncomputable def c2799trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3cb30f23c3c8f032cf334fccdff33430f2
noncomputable def c2799trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcc3ff00f3cc3ff003cf3c8fcf2ff3c8f00f
noncomputable def c2799tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2799trl c2799trr
noncomputable def c2799t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15565) c2799tl c2799tr
noncomputable def c2799S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 6 3 2 0xfcfcc3f00), c2799t⟩
theorem c2799tll_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799tll.values = true := by
  decide +kernel
theorem c2799tlr_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799tlr.values = true := by
  decide +kernel
theorem c2799tl_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13116) c2799tll c2799tlr (by decide +kernel) c2799tll_closed c2799tlr_closed
theorem c2799trl_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799trl.values = true := by
  decide +kernel
theorem c2799trr_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799trr.values = true := by
  decide +kernel
theorem c2799tr_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2799trl c2799trr (by decide +kernel) c2799trl_closed c2799trr_closed
theorem c2799t_closed : every (GhostNGram.checkLocal c2799M c2799S 2) c2799t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15565) c2799tl c2799tr (by decide +kernel) c2799tl_closed c2799tr_closed
noncomputable def c2799 : VerifiedNonhalting4 := ⟨c2799M,
  GhostNGram.check_neverHalts c2799M c2799S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2799t_closed)⟩
noncomputable def c2800M : Machine 4 := unpackMachine4 3138308677
noncomputable def c2800tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332ccc80cdc337c32c0c40f100c0c3030f30f1
noncomputable def c2800tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c30fcc3cf0ff30cc0ffccbc03330fc0f
noncomputable def c2800t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2800tl c2800tr
noncomputable def c2800S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2800t⟩
theorem c2800tl_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tl.values = true := by
  decide +kernel
theorem c2800tr_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800tr.values = true := by
  decide +kernel
theorem c2800t_closed : every (GhostNGram.checkLocal c2800M c2800S 1) c2800t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2800tl c2800tr (by decide +kernel) c2800tl_closed c2800tr_closed
noncomputable def c2800 : VerifiedNonhalting4 := ⟨c2800M,
  GhostNGram.check_neverHalts c2800M c2800S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2800t_closed)⟩
noncomputable def c2801M : Machine 4 := unpackMachine4 3138316677
noncomputable def c2801tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2139cdd74056006ebe1015801cdd74aba0000ba12ae8000dd740080e7375d042f39ce6e010b80739b8042e39ce6e0002800058c0000000060174b80001802b2e000e6e00000003281
noncomputable def c2801tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4e6ec43015601bb14c0028dd862f0001376205c0558008a1f000a39bb0cc00061084030000ec2100cab38000403002139baf8405580003820000842100c0004dd8403
noncomputable def c2801t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2162617313) c2801tl c2801tr
noncomputable def c2801S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x9bb139cc73980739cdc39b80373b08c21084200018000), (unpackWindows 6 3 5 0xaba0010015802ac0028000), c2801t⟩
theorem c2801tl_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801tl.values = true := by
  decide +kernel
theorem c2801tr_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801tr.values = true := by
  decide +kernel
theorem c2801t_closed : every (GhostNGram.checkLocal c2801M c2801S 2) c2801t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2162617313) c2801tl c2801tr (by decide +kernel) c2801tl_closed c2801tr_closed
noncomputable def c2801 : VerifiedNonhalting4 := ⟨c2801M,
  GhostNGram.check_neverHalts c2801M c2801S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2801t_closed)⟩
noncomputable def c2802M : Machine 4 := unpackMachine4 3138388677
noncomputable def c2802tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb03d03f70fdc0c40f100c0c3030f30f1
noncomputable def c2802tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccf3fcbff2f3c83f2cfcbc03
noncomputable def c2802t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2802tl c2802tr
noncomputable def c2802S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2802t⟩
theorem c2802tl_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tl.values = true := by
  decide +kernel
theorem c2802tr_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802tr.values = true := by
  decide +kernel
theorem c2802t_closed : every (GhostNGram.checkLocal c2802M c2802S 1) c2802t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2802tl c2802tr (by decide +kernel) c2802tl_closed c2802tr_closed
noncomputable def c2802 : VerifiedNonhalting4 := ⟨c2802M,
  GhostNGram.check_neverHalts c2802M c2802S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2802t_closed)⟩
noncomputable def c2803M : Machine 4 := unpackMachine4 8258244677
noncomputable def c2803t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03fc32f00cc0ff0f00f100c003c30f0c32
noncomputable def c2803S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2803t⟩
theorem c2803t_closed : every (GhostNGram.checkLocal c2803M c2803S 1) c2803t.values = true := by
  decide +kernel
noncomputable def c2803 : VerifiedNonhalting4 := ⟨c2803M,
  GhostNGram.check_neverHalts c2803M c2803S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2803t_closed)⟩
noncomputable def c2804M : Machine 4 := unpackMachine4 9538292677
noncomputable def c2804t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc32f034c32f00c0f10034c3c00c003cf0f0c0d
noncomputable def c2804S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2804t⟩
theorem c2804t_closed : every (GhostNGram.checkLocal c2804M c2804S 1) c2804t.values = true := by
  decide +kernel
noncomputable def c2804 : VerifiedNonhalting4 := ⟨c2804M,
  GhostNGram.check_neverHalts c2804M c2804S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2804t_closed)⟩
noncomputable def c2805M : Machine 4 := unpackMachine4 9538348677
noncomputable def c2805t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc32f0cbc0300f4c3d00c0c3c03c7c3d
noncomputable def c2805S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2805t⟩
theorem c2805t_closed : every (GhostNGram.checkLocal c2805M c2805S 1) c2805t.values = true := by
  decide +kernel
noncomputable def c2805 : VerifiedNonhalting4 := ⟨c2805M,
  GhostNGram.check_neverHalts c2805M c2805S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2805t_closed)⟩
noncomputable def c2806M : Machine 4 := unpackMachine4 10837444677
noncomputable def c2806t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc0e0038c0ef00c0f130c8c3c00c003cf0f3c32
noncomputable def c2806S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2806t⟩
theorem c2806t_closed : every (GhostNGram.checkLocal c2806M c2806S 1) c2806t.values = true := by
  decide +kernel
noncomputable def c2806 : VerifiedNonhalting4 := ⟨c2806M,
  GhostNGram.check_neverHalts c2806M c2806S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2806t_closed)⟩
noncomputable def c2807M : Machine 4 := unpackMachine4 10869444677
noncomputable def c2807t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0ff00cc0f30fbc3200fbc3e03c4cfcf3f0c3c00c00f003f03f1
noncomputable def c2807S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2807t⟩
theorem c2807t_closed : every (GhostNGram.checkLocal c2807M c2807S 1) c2807t.values = true := by
  decide +kernel
noncomputable def c2807 : VerifiedNonhalting4 := ⟨c2807M,
  GhostNGram.check_neverHalts c2807M c2807S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2807t_closed)⟩
noncomputable def c2808M : Machine 4 := unpackMachine4 14658292677
noncomputable def c2808t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff00cc3f33cbccdf0cbcf203c4f3cfcf0c3c00c3c300cf0ccd
noncomputable def c2808S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2808t⟩
theorem c2808t_closed : every (GhostNGram.checkLocal c2808M c2808S 1) c2808t.values = true := by
  decide +kernel
noncomputable def c2808 : VerifiedNonhalting4 := ⟨c2808M,
  GhostNGram.check_neverHalts c2808M c2808S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2808t_closed)⟩
noncomputable def c2809M : Machine 4 := unpackMachine4 15938292677
noncomputable def c2809t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fccf2f337c32f3c80f1fcf3c310cf0030f0c0c3c3cf0ccd
noncomputable def c2809S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2809t⟩
theorem c2809t_closed : every (GhostNGram.checkLocal c2809M c2809S 1) c2809t.values = true := by
  decide +kernel
noncomputable def c2809 : VerifiedNonhalting4 := ⟨c2809M,
  GhostNGram.check_neverHalts c2809M c2809S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2809t_closed)⟩
noncomputable def c2810M : Machine 4 := unpackMachine4 15938316677
noncomputable def c2810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c40f133c7c3c00c3c3030f3c31
noncomputable def c2810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfc33f3cfcc3ff337c32f00fc3f
noncomputable def c2810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3277) c2810tl c2810tr
noncomputable def c2810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2810t⟩
theorem c2810tl_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tl.values = true := by
  decide +kernel
theorem c2810tr_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810tr.values = true := by
  decide +kernel
theorem c2810t_closed : every (GhostNGram.checkLocal c2810M c2810S 1) c2810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3277) c2810tl c2810tr (by decide +kernel) c2810tl_closed c2810tr_closed
noncomputable def c2810 : VerifiedNonhalting4 := ⟨c2810M,
  GhostNGram.check_neverHalts c2810M c2810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2810t_closed)⟩
noncomputable def c2811M : Machine 4 := unpackMachine4 15938396677
noncomputable def c2811t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffc0330fc3fff3f40f133f4c3c00c3c30f0c7c32
noncomputable def c2811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2811t⟩
theorem c2811t_closed : every (GhostNGram.checkLocal c2811M c2811S 1) c2811t.values = true := by
  decide +kernel
noncomputable def c2811 : VerifiedNonhalting4 := ⟨c2811M,
  GhostNGram.check_neverHalts c2811M c2811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2811t_closed)⟩
noncomputable def c2812M : Machine 4 := unpackMachine4 21061444677
noncomputable def c2812t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffc0330fcc0ef3c7c32f0380f133f3cfcf0f0030c0c0c3c03f0cf1
noncomputable def c2812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2812t⟩
theorem c2812t_closed : every (GhostNGram.checkLocal c2812M c2812S 1) c2812t.values = true := by
  decide +kernel
noncomputable def c2812 : VerifiedNonhalting4 := ⟨c2812M,
  GhostNGram.check_neverHalts c2812M c2812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2812t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
