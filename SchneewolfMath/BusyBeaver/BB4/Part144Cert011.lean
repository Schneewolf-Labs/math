import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part144
noncomputable def c938M : Machine 4 := unpackMachine4 9021548457
noncomputable def c938tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30313fc3ff03030cf000c0c30f0c3cf0
noncomputable def c938tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd0cf733d03f40f10cc73313cc70f1
noncomputable def c938tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c938tll c938tlr
noncomputable def c938trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfe30fbc3e33f8cc20ff73fd3ff4fc2
noncomputable def c938trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3c3cfcf3f0cffffb00f033cccf
noncomputable def c938tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c938trl c938trr
noncomputable def c938t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c938tl c938tr
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c938t⟩
theorem c938tll_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tll.values = true := by
  decide +kernel
theorem c938tlr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tlr.values = true := by
  decide +kernel
theorem c938tl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c938tll c938tlr (by decide +kernel) c938tll_closed c938tlr_closed
theorem c938trl_closed : every (GhostNGram.checkLocal c938M c938S 1) c938trl.values = true := by
  decide +kernel
theorem c938trr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938trr.values = true := by
  decide +kernel
theorem c938tr_closed : every (GhostNGram.checkLocal c938M c938S 1) c938tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c938trl c938trr (by decide +kernel) c938trl_closed c938trr_closed
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c938tl c938tr (by decide +kernel) c938tl_closed c938tr_closed
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 10301068457
noncomputable def c939tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c7cf103c7cccc0c70f1f0330f03030c3000c303003c0ccc
noncomputable def c939tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cffc0b3023c08c3e30080fdc3f7ff1cfc4ff1c0f4302
noncomputable def c939t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c939tl c939tr
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c939t⟩
theorem c939tl_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tl.values = true := by
  decide +kernel
theorem c939tr_closed : every (GhostNGram.checkLocal c939M c939S 1) c939tr.values = true := by
  decide +kernel
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c939tl c939tr (by decide +kernel) c939tl_closed c939tr_closed
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 10301228457
noncomputable def c940t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf3c08302cc08c3e03f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c940t⟩
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  decide +kernel
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 10301868457
noncomputable def c941tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc333f0cc3c03cf0cf3c33330cfcc00c30000c33030cf0c030f0
noncomputable def c941tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c0fd30cc40f3133cc4c031330c40c0ccffc0300c0f0300331
noncomputable def c941tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c941tll c941tlr
noncomputable def c941trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfcf830fecc0fb3c3ecccf8330203c080ffd00ff4c3fd33ff43f02
noncomputable def c941trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3ccfcf3333c03cf30f3c3ffecfff833fe0f3fb3cfeccff8c0cf
noncomputable def c941tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c941trl c941trr
noncomputable def c941t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c941tl c941tr
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c941t⟩
theorem c941tll_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tll.values = true := by
  decide +kernel
theorem c941tlr_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tlr.values = true := by
  decide +kernel
theorem c941tl_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c941tll c941tlr (by decide +kernel) c941tll_closed c941tlr_closed
theorem c941trl_closed : every (GhostNGram.checkLocal c941M c941S 2) c941trl.values = true := by
  decide +kernel
theorem c941trr_closed : every (GhostNGram.checkLocal c941M c941S 2) c941trr.values = true := by
  decide +kernel
theorem c941tr_closed : every (GhostNGram.checkLocal c941M c941S 2) c941tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c941trl c941trr (by decide +kernel) c941trl_closed c941trr_closed
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 2) c941t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c941tl c941tr (by decide +kernel) c941tl_closed c941tr_closed
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 10302028457
noncomputable def c942t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3033cc0fd0cc0b303e300c400f1000c330300c0300c3d
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c942t⟩
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 2) c942t.values = true := by
  decide +kernel
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 10302828457
noncomputable def c943tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c0c00c0c303033031
noncomputable def c943tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33cc3e033cf32c3f4332cccbf32
noncomputable def c943t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c943tl c943tr
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c943t⟩
theorem c943tl_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tl.values = true := by
  decide +kernel
theorem c943tr_closed : every (GhostNGram.checkLocal c943M c943S 1) c943tr.values = true := by
  decide +kernel
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c943tl c943tr (by decide +kernel) c943tl_closed c943tr_closed
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 10303468457
noncomputable def c944tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x20f5f6990054037da64002005f69900006ecf6c0015005f69900543d7da64000bbb3da80002aec740c0000bb3e0500002ec718000000000600a828000180000a0001030002eecf434
noncomputable def c944tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a28002f3d410a000bcf501500ddb2f40080176cbd0020f5db2f40543f76cbd015005db2740540003995000167b665400058e328101500000a040000003281000167b4a040543d76c9d
noncomputable def c944tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22615153252) c944tll c944tlr
noncomputable def c944trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x200dd9f480543f767d20027bb3d6d914ceecfdae8533bb3f6b805403767d2453200036b8a89800058e000a05d9e88a8a59fbcf5042967af3d4a8a001bcf50000f5d8e0a14c8000dae
noncomputable def c944trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2a2967eed9c10a59fbb672a28006ed9c054000bb4f000167aed3c10a001bb67453200037b8a8c801beda2a3367efb68a8cd9ebeda2a32002fb6810c800beda043367afb6914ceecfdee
noncomputable def c944tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2214029266) c944trl c944trr
noncomputable def c944t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724333149429) c944tl c944tr
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x167ec00dbf7606ecf5d80bb6ecfb3d6002d7638000), (unpackWindows 6 3 5 0x10a1514002002a00028000), c944t⟩
theorem c944tll_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tll.values = true := by
  decide +kernel
theorem c944tlr_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tlr.values = true := by
  decide +kernel
theorem c944tl_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22615153252) c944tll c944tlr (by decide +kernel) c944tll_closed c944tlr_closed
theorem c944trl_closed : every (GhostNGram.checkLocal c944M c944S 2) c944trl.values = true := by
  decide +kernel
theorem c944trr_closed : every (GhostNGram.checkLocal c944M c944S 2) c944trr.values = true := by
  decide +kernel
theorem c944tr_closed : every (GhostNGram.checkLocal c944M c944S 2) c944tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2214029266) c944trl c944trr (by decide +kernel) c944trl_closed c944trr_closed
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 2) c944t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724333149429) c944tl c944tr (by decide +kernel) c944tl_closed c944tr_closed
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 10303628457
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c4c031003c4c0f1cc030330c000c330300c033330c
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333c333ecccf8c0cf0cccb3332033f4ccfd00ccb303e
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 2) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 2) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 11708908457
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfcc0cc3e0c0cf0303f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 11964908457
noncomputable def c947tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc333f0cc3c03cf0cf3c33330cfcc00c30000c33030cf0c030f0
noncomputable def c947tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c0fd30cc40f3133cc4c031330c40c0ccffc0300c0f0300331
noncomputable def c947tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c947tll c947tlr
noncomputable def c947trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf3fb3cfecfcf830fecc3fb303ecf0f80ffd00ff4c3fd33ff7333e
noncomputable def c947trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3ccfcf3333c03cf30f3c0f030fc0f3ffeccff83ffe0cc0cc0cf
noncomputable def c947tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13310) c947trl c947trr
noncomputable def c947t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c947tl c947tr
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c947t⟩
theorem c947tll_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tll.values = true := by
  decide +kernel
theorem c947tlr_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tlr.values = true := by
  decide +kernel
theorem c947tl_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c947tll c947tlr (by decide +kernel) c947tll_closed c947tlr_closed
theorem c947trl_closed : every (GhostNGram.checkLocal c947M c947S 2) c947trl.values = true := by
  decide +kernel
theorem c947trr_closed : every (GhostNGram.checkLocal c947M c947S 2) c947trr.values = true := by
  decide +kernel
theorem c947tr_closed : every (GhostNGram.checkLocal c947M c947S 2) c947tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13310) c947trl c947trr (by decide +kernel) c947trl_closed c947trr_closed
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 2) c947t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c947tl c947tr (by decide +kernel) c947tl_closed c947tr_closed
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 12348908457
noncomputable def c948tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf103c70f133c7c0c00c0c303033031
noncomputable def c948tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33ff33033f333c3f4c3e0cccf33
noncomputable def c948t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c948tl c948tr
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c948t⟩
theorem c948tl_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tl.values = true := by
  decide +kernel
theorem c948tr_closed : every (GhostNGram.checkLocal c948M c948S 1) c948tr.values = true := by
  decide +kernel
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c948tl c948tr (by decide +kernel) c948tl_closed c948tr_closed
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 12668908457
noncomputable def c949tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcf1333c4c031003c4c0f1cc030330c000c330300c033330c
noncomputable def c949tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333c3333cccccc0cf0ccfb333e033f4ccfdcc0f80333
noncomputable def c949t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c949tl c949tr
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c949t⟩
theorem c949tl_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tl.values = true := by
  decide +kernel
theorem c949tr_closed : every (GhostNGram.checkLocal c949M c949S 2) c949tr.values = true := by
  decide +kernel
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 2) c949t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c949tl c949tr (by decide +kernel) c949tl_closed c949tr_closed
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 15422188457
noncomputable def c950t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffc0203f70fd30f80f1c3c4c0c00c0c30c0c4c3d
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c950t⟩
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  decide +kernel
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 15423788457
noncomputable def c951tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdf0f40fdc3f40f1c3c4c0c00c0c30c0c4c3d
noncomputable def c951tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff3fc3ffcffc0ffc3fccfe30fbc3ef3f8cff
noncomputable def c951t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c951tl c951tr
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c951t⟩
theorem c951tl_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tl.values = true := by
  decide +kernel
theorem c951tr_closed : every (GhostNGram.checkLocal c951M c951S 1) c951tr.values = true := by
  decide +kernel
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c951tl c951tr (by decide +kernel) c951tl_closed c951tr_closed
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 18492908457
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffc3ffc03c3f4c3e30fc0f1c3c4c0c00c0c30c0c40fd
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0x3c0), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 19132908457
noncomputable def c953tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfef3f80fdc3f4c3ec0c40f100c0c3030330f1
noncomputable def c953tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc3fccff30ffc3f03ffcff
noncomputable def c953t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c953tl c953tr
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c953t⟩
theorem c953tl_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tl.values = true := by
  decide +kernel
theorem c953tr_closed : every (GhostNGram.checkLocal c953M c953S 1) c953tr.values = true := by
  decide +kernel
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c953tl c953tr (by decide +kernel) c953tl_closed c953tr_closed
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 20540908457
noncomputable def c954tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fc4c0fd0ff30c031003c43ff00c03033f0000c3303003fc033cc
noncomputable def c954tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfffcfff8c0ff30ffc33feccffb303e03ff4cffdcc3f83ffe
noncomputable def c954t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c954tl c954tr
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c954t⟩
theorem c954tl_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tl.values = true := by
  decide +kernel
theorem c954tr_closed : every (GhostNGram.checkLocal c954M c954S 2) c954tr.values = true := by
  decide +kernel
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 2) c954t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c954tl c954tr (by decide +kernel) c954tl_closed c954tr_closed
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 21821388457
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcfc40f1c3c43f13333ccc00c0c303033031
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcc0230f80ffc3f4002ffc703d03f7002
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 1) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 1) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 23101068457
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133c70ccc0c40f13033c0c00c303030c00cc
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffc3fcfc2ff08c3e30083c200f40fdc3f73c2
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 23101228457
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f083c2cf08c3e03f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 23101548457
noncomputable def c958t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ff3f083c2cf08c3e03f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c958t⟩
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  decide +kernel
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 23101868457
noncomputable def c959tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xa67c001a9d119f0006a74867c001a9d010cddcbf5cf532002fd70a8cddcbf5cf533772fd70a8c800bf5c000abbb90300002eee8140000bbb860000000001802a0a0000603d4c8000180000a000103010c800bf5c
noncomputable def c959tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x219f2eeeeada67c0003ab519f2eeeead467c0003ab40540003995cfa8000326619f0000ead0000000ca07d4caeee6f801500000a04a8caeee6f8867cbbea9d299f2efaa740432bbb9be00005dc3281
noncomputable def c959tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1210961603188) c959tll c959tlr
noncomputable def c959trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a26bbb96d80028177722000ae5ddc88a89800058ecfa8e5df3a73ee8000302f526000163b3ea5dcd9e5015177367940085dcd9e50020e5df2e40540177cb9002005df2e40543977cb9cfa8000e7973ea0177ce9
noncomputable def c959trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x33ea5dcbbcf0151772ef3c0085dcbbcf0150002ef3e19f3977752a67ce5ddd4b3ea000bbcfa67c05ddd4919f0177752867c05ddd4b3eeb977d3af526bbb96db3ee8177d3a0000e5ddd0919f3977752
noncomputable def c959tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 71318824374) c959trl c959trr
noncomputable def c959t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2860228996781) c959tl c959tr
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1cbb81775ddd772c0058000), (unpackWindows 11 3 5 0x14cfa19f233ef5320864a8ce7d4002002a00028000), c959t⟩
theorem c959tll_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tll.values = true := by
  decide +kernel
theorem c959tlr_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tlr.values = true := by
  decide +kernel
theorem c959tl_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1210961603188) c959tll c959tlr (by decide +kernel) c959tll_closed c959tlr_closed
theorem c959trl_closed : every (GhostNGram.checkLocal c959M c959S 2) c959trl.values = true := by
  decide +kernel
theorem c959trr_closed : every (GhostNGram.checkLocal c959M c959S 2) c959trr.values = true := by
  decide +kernel
theorem c959tr_closed : every (GhostNGram.checkLocal c959M c959S 2) c959tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 71318824374) c959trl c959trr (by decide +kernel) c959trl_closed c959trr_closed
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 2) c959t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2860228996781) c959tl c959tr (by decide +kernel) c959tl_closed c959tr_closed
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 23102028457
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303fcc0fd0cf0b303e300c400f1000c330300c0300f3d
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 2) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 23103468457
noncomputable def c961tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcffd30ff40ffd303f400f103fc403fd0ff3033cc03f300ff0000c330300c030c031
noncomputable def c961tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff00fff3ffe303fcc3ffccffb30fe0cffb303e03fc83ff20c3f83ffe
noncomputable def c961t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c961tl c961tr
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c961t⟩
theorem c961tl_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tl.values = true := by
  decide +kernel
theorem c961tr_closed : every (GhostNGram.checkLocal c961M c961S 2) c961tr.values = true := by
  decide +kernel
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 2) c961t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c961tl c961tr (by decide +kernel) c961tl_closed c961tr_closed
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 23103628457
noncomputable def c962tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff4cffd03fc4c0fd30ff43fcc300c4300c000c330300cf3000f1
noncomputable def c962tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfffcfff8c0ff30ffc33feccffb303e03fc83ff2cc3f83ffe
noncomputable def c962t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c962tl c962tr
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c962t⟩
theorem c962tl_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tl.values = true := by
  decide +kernel
theorem c962tr_closed : every (GhostNGram.checkLocal c962M c962S 2) c962tr.values = true := by
  decide +kernel
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 2) c962t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c962tl c962tr (by decide +kernel) c962tl_closed c962tr_closed
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 24508908457
noncomputable def c963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff0ffcf0cc3e0f0cfc303f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c963t⟩
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  decide +kernel
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 25148908457
noncomputable def c964tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3e3ff4cfdf3f7ffd03f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c964tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffff303ff3f3fff83f33fcf0ff
noncomputable def c964t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c964tl c964tr
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c964t⟩
theorem c964tl_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tl.values = true := by
  decide +kernel
theorem c964tr_closed : every (GhostNGram.checkLocal c964M c964S 1) c964tr.values = true := by
  decide +kernel
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c964tl c964tr (by decide +kernel) c964tl_closed c964tr_closed
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 25404908457
noncomputable def c965tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcffd30ff40ffd303f400f103fc403fd0ff3033cc03f300ff0000c330300c030c031
noncomputable def c965tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff00ffc3ff3303fcc3ff0cfcc3ffecfff833fe0c3fb30feccff80ff3
noncomputable def c965t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c965tl c965tr
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c965t⟩
theorem c965tl_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tl.values = true := by
  decide +kernel
theorem c965tr_closed : every (GhostNGram.checkLocal c965M c965S 2) c965tr.values = true := by
  decide +kernel
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 2) c965t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c965tl c965tr (by decide +kernel) c965tl_closed c965tr_closed
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 25468908457
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff4cffd03fc4c0fd30ff43fcc300c4300c000c330300cf3000f1
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffccfff0ffccc0ff30fff3ffe0cfcf33fecc3f833fe0fff80ff3
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208958) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 2) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 2) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208958) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 308457
noncomputable def c967tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf1c330031c0c4c0c00c0c3000300cc
noncomputable def c967tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f083c2cf080c200f40fdc3f70c2
noncomputable def c967t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c967tl c967tr
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c967t⟩
theorem c967tl_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tl.values = true := by
  decide +kernel
theorem c967tr_closed : every (GhostNGram.checkLocal c967M c967S 1) c967tr.values = true := by
  decide +kernel
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c967tl c967tr (by decide +kernel) c967tl_closed c967tr_closed
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 468457
noncomputable def c968t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f080fdc3f43c2c0c40f100c0c3030330f1
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c968t⟩
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  decide +kernel
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 1293428457
noncomputable def c969t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33800f3f083c2cf080ce03f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c969t⟩
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  decide +kernel
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 2573428457
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033b0cecf0b0fd0f08fc2c3c703103c4c0c00c0c3000c40fd
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 3853428457
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033b0cecf080020f08fc203f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 7693428457
noncomputable def c972tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c4c0c00c303030c3c0c
noncomputable def c972tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff080cec33b3c203f70fd0f08fc2
noncomputable def c972t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c972tl c972tr
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c972t⟩
theorem c972tl_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tl.values = true := by
  decide +kernel
theorem c972tr_closed : every (GhostNGram.checkLocal c972M c972S 1) c972tr.values = true := by
  decide +kernel
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c972tl c972tr (by decide +kernel) c972tl_closed c972tr_closed
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 8973428457
noncomputable def c973t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf033b0cecf0b0fd0f08fc2c3c703103c4c0c00c0c3000c40fd
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c973t⟩
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  decide +kernel
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 10253428457
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0cec33b3c2c0083c23f0b0fdc3c40fdc0c403030c0c0c03c4002
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 14093428457
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33803f3f083c2cf080ce03f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 15373428457
noncomputable def c976tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c4c3d303303100c0c30f0c0c31
noncomputable def c976tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3cecf3803f3f080ce33f43c2cf0b0ce
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c976t⟩
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  decide +kernel
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 16653428457
noncomputable def c977tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3030300f1
noncomputable def c977tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0cec33b3c2c008c020f08fc2
noncomputable def c977t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c977tl c977tr
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c977t⟩
theorem c977tl_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tl.values = true := by
  decide +kernel
theorem c977tr_closed : every (GhostNGram.checkLocal c977M c977S 1) c977tr.values = true := by
  decide +kernel
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c977tl c977tr (by decide +kernel) c977tl_closed c977tr_closed
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 21773428457
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc33803f3f083c2cf080ce03f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 93428457
noncomputable def c979tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3033c0c33300f000c303030c30f0
noncomputable def c979tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7cf103c70f133c43f1
noncomputable def c979tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c979tll c979tlr
noncomputable def c979trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0b3c23f0bcc203f70fd33083c2
noncomputable def c979trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc0f3033c0fc03033b0ce300c303
noncomputable def c979tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c979trl c979trr
noncomputable def c979t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c979tl c979tr
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c979t⟩
theorem c979tll_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tll.values = true := by
  decide +kernel
theorem c979tlr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tlr.values = true := by
  decide +kernel
theorem c979tl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c979tll c979tlr (by decide +kernel) c979tll_closed c979tlr_closed
theorem c979trl_closed : every (GhostNGram.checkLocal c979M c979S 1) c979trl.values = true := by
  decide +kernel
theorem c979trr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979trr.values = true := by
  decide +kernel
theorem c979tr_closed : every (GhostNGram.checkLocal c979M c979S 1) c979tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c979trl c979trr (by decide +kernel) c979trl_closed c979trr_closed
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c979tl c979tr (by decide +kernel) c979tl_closed c979tr_closed
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 157428457
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c0c303cc0c0cecf08fc2c33b0fdc3c40fdc0c403030c0c0c03c43c2
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 221428457
noncomputable def c981tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c3080fdc3f4002c0c40f100c0c3030330f1
noncomputable def c981tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0f0030c0f303033b0cecf08fc20038003
noncomputable def c981t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c981tl c981tr
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c981t⟩
theorem c981tl_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tl.values = true := by
  decide +kernel
theorem c981tr_closed : every (GhostNGram.checkLocal c981M c981S 1) c981tr.values = true := by
  decide +kernel
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c981tl c981tr (by decide +kernel) c981tl_closed c981tr_closed
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 413428457
noncomputable def c982tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c030f0cc3c03cf0cf0c33330000c33030030c33f30
noncomputable def c982tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc4c031330c403310c0300c0cccfc03ff0cffc03c0c
noncomputable def c982tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c982tll c982tlr
noncomputable def c982trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f080ffd33ff433c2333f403fd33cc400f1303f4c3fd
noncomputable def c982trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0333f38330303c0cc3ce30338ccce00f380fce
noncomputable def c982tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c982trl c982trr
noncomputable def c982t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c982tl c982tr
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c982t⟩
theorem c982tll_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tll.values = true := by
  decide +kernel
theorem c982tlr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tlr.values = true := by
  decide +kernel
theorem c982tl_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c982tll c982tlr (by decide +kernel) c982tll_closed c982tlr_closed
theorem c982trl_closed : every (GhostNGram.checkLocal c982M c982S 2) c982trl.values = true := by
  decide +kernel
theorem c982trr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982trr.values = true := by
  decide +kernel
theorem c982tr_closed : every (GhostNGram.checkLocal c982M c982S 2) c982tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c982trl c982trr (by decide +kernel) c982trl_closed c982trr_closed
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 2) c982t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c982tl c982tr (by decide +kernel) c982tl_closed c982tr_closed
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 477428457
noncomputable def c983tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f30ff03030f0c3cc3f3000c0c30f0c0cf0
noncomputable def c983tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f403dc0f733d03c70f1c0c4c31ccc73f1
noncomputable def c983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c983tll c983tlr
noncomputable def c983trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300e0c3b3c23f0800ec308cc20ff73fd03083c2
noncomputable def c983trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f303cf38003033b0ce0f3b003
noncomputable def c983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c983trl c983trr
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c983t⟩
theorem c983tll_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tll.values = true := by
  decide +kernel
theorem c983tlr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tlr.values = true := by
  decide +kernel
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c983tll c983tlr (by decide +kernel) c983tll_closed c983tlr_closed
theorem c983trl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983trl.values = true := by
  decide +kernel
theorem c983trr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983trr.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c983trl c983trr (by decide +kernel) c983trl_closed c983trr_closed
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 541428457
noncomputable def c984tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3031ccc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c984tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0083fdcff4002ccf40fdc3c73f1c0f70fd
noncomputable def c984tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c984tll c984tlr
noncomputable def c984trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc38fc2003b00e33083c20c0b302030b3c2
noncomputable def c984trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc030c0f303cf38003033b0ce0f3b003
noncomputable def c984tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13070) c984trl c984trr
noncomputable def c984t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c984tl c984tr
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c984t⟩
theorem c984tll_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tll.values = true := by
  decide +kernel
theorem c984tlr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tlr.values = true := by
  decide +kernel
theorem c984tl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c984tll c984tlr (by decide +kernel) c984tll_closed c984tlr_closed
theorem c984trl_closed : every (GhostNGram.checkLocal c984M c984S 1) c984trl.values = true := by
  decide +kernel
theorem c984trr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984trr.values = true := by
  decide +kernel
theorem c984tr_closed : every (GhostNGram.checkLocal c984M c984S 1) c984tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13070) c984trl c984trr (by decide +kernel) c984trl_closed c984trr_closed
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c984tl c984tr (by decide +kernel) c984tl_closed c984tr_closed
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 733428457
noncomputable def c985tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc0c40f1c3c4ff0ffc0cf000c0c30f3c0c0c
noncomputable def c985tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xccccf330f3b3ce0cccfc203383c2cff4ffdcf0b0ce
noncomputable def c985t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c985tl c985tr
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c985t⟩
theorem c985tl_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tl.values = true := by
  decide +kernel
theorem c985tr_closed : every (GhostNGram.checkLocal c985M c985S 1) c985tr.values = true := by
  decide +kernel
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c985tl c985tr (by decide +kernel) c985tl_closed c985tr_closed
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 797428457
noncomputable def c986tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f70f133c7cf1f03303100c0c3030300f1
noncomputable def c986tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf33ff080ce0f0b3c23f0b0ce
noncomputable def c986t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c986tl c986tr
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c986t⟩
theorem c986tl_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tl.values = true := by
  decide +kernel
theorem c986tr_closed : every (GhostNGram.checkLocal c986M c986S 1) c986tr.values = true := by
  decide +kernel
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c986tl c986tr (by decide +kernel) c986tl_closed c986tr_closed
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 861428457
noncomputable def c987tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f30b002c3f4002f0080f1c3c4c0c00c0c30c0c40fd
noncomputable def c987tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff33f0cc333cccc0cec33bfc2cf08fc2c038c33
noncomputable def c987t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c987tl c987tr
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c987t⟩
theorem c987tl_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tl.values = true := by
  decide +kernel
theorem c987tr_closed : every (GhostNGram.checkLocal c987M c987S 1) c987tr.values = true := by
  decide +kernel
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c987tl c987tr (by decide +kernel) c987tl_closed c987tr_closed
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 1053428457
noncomputable def c988tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33030cc0c03333f0cffc03c0ccc3c33f30003c33c30000c33030cccc33cf0
noncomputable def c988tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cf40f3d330f4c03d030f4033d00fc4cf31003c4cc310f330c03130cc4003d
noncomputable def c988tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3276) c988tll c988tlr
noncomputable def c988trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3038cc0e0003833c20ff08c00e0330800c20c308c3fd303f4ccfd33ff43cc2
noncomputable def c988trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33330fccc0c33000cc30330f0ccccce30f38cf0e30c380f0e30338cfce
noncomputable def c988tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 782) c988trl c988trr
noncomputable def c988t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c988tl c988tr
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c988t⟩
theorem c988tll_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tll.values = true := by
  decide +kernel
theorem c988tlr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tlr.values = true := by
  decide +kernel
theorem c988tl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3276) c988tll c988tlr (by decide +kernel) c988tll_closed c988tlr_closed
theorem c988trl_closed : every (GhostNGram.checkLocal c988M c988S 2) c988trl.values = true := by
  decide +kernel
theorem c988trr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988trr.values = true := by
  decide +kernel
theorem c988tr_closed : every (GhostNGram.checkLocal c988M c988S 2) c988tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 782) c988trl c988trr (by decide +kernel) c988trl_closed c988trr_closed
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 2) c988t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c988tl c988tr (by decide +kernel) c988tl_closed c988tr_closed
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 1117428457
noncomputable def c989tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c0fd003c4c0f1033c4330cccc30300c000c33030cc030c031
noncomputable def c989tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3333ccccc0cce333380333ccf0800ce333f403c20cf08c0ce
noncomputable def c989t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c989tl c989tr
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c989t⟩
theorem c989tl_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tl.values = true := by
  decide +kernel
theorem c989tr_closed : every (GhostNGram.checkLocal c989M c989S 2) c989tr.values = true := by
  decide +kernel
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 2) c989t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c989tl c989tr (by decide +kernel) c989tl_closed c989tr_closed
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 1181428457
noncomputable def c990tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c990tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33fd03f70fd0ff703d03c70f1cfc733d
noncomputable def c990tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c990tll c990tlr
noncomputable def c990trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x330e003b00e0c3b3c2c308cc20f08fc2
noncomputable def c990trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3330cc333cccc033c3383cecf3b033
noncomputable def c990tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c990trl c990trr
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c990t⟩
theorem c990tll_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tll.values = true := by
  decide +kernel
theorem c990tlr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tlr.values = true := by
  decide +kernel
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c990tll c990tlr (by decide +kernel) c990tll_closed c990tlr_closed
theorem c990trl_closed : every (GhostNGram.checkLocal c990M c990S 1) c990trl.values = true := by
  decide +kernel
theorem c990trr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990trr.values = true := by
  decide +kernel
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 1) c990tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c990trl c990trr (by decide +kernel) c990trl_closed c990trr_closed
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 1325428457
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c4c0c00c303030c3c0c
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0fff080fec3fb3c203f70fd0f08fc2
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 1) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 2605428457
noncomputable def c992t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f8c0f3f083c2cf080fe03f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c992t⟩
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  decide +kernel
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 3885428457
noncomputable def c993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303c0fec3fb3c2c0083c23f0b0fdc3c40fdc0c403030c0c0c03c4002
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c993t⟩
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  decide +kernel
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 7725428457
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c4031c0c700c00c0c300030c0c
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c0fec3fb3c203f70fd0f08fc2
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 14125428457
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3c40fdc3f7c0cc0c7c3000c0c3030300f1
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff3ffbffe30ff0fe0ffbfc2cf08fc203fb3fe
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 1) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 15405428457
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43c2c3f7c3d03f4cfd03c7031f0c7c3000c0c3030330f1
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30fcffefffbc3f0ff8cfef3f80fe3f0bfc2c3fb3fe
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 16685428457
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x2c3c40fdc3f703100c0c3030300f1
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fec3f8fc2f0083c2cf0bfc2
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 21805428457
noncomputable def c998t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f8c3f3f083c2cf080fe03f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c998t⟩
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  decide +kernel
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 23085428457
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f8c3f3f083c2cf080fe03f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 125428457
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfdc3f70f1c0c40f100f40ccc33000c00c0c303030031
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf0cfc3030f0c30f0c03e03fb3c2c3083c23f0b0fe
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 189428457
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c0fecf08fc2c3fb0fdc3c40fdc0c403030c0c0c03c43c2
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 253428457
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f0c3c3cf0c0fecf08fc2c3fb0fdc3c40fdc0c403030c0c0c03c43c2
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 445428457
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c430cc300c4030c000c330300c0300f0c
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf0cc0fe0c30c33c2300f4c0fd0c308c03e
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 2) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 509428457
noncomputable def c1004tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccc3f33ff03030f0c33c3cf000c0c303cc0ff0
noncomputable def c1004tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f703d0cf733d03c70f10cc73313cc73f1
noncomputable def c1004tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1004tll c1004tlr
noncomputable def c1004trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303e0cfb3c23f0803ec308cc2cff4ffd03083c2
noncomputable def c1004trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3cff80c303fb0fe0ffb0c3
noncomputable def c1004tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1004trl c1004trr
noncomputable def c1004t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1004tl c1004tr
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1004t⟩
theorem c1004tll_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tll.values = true := by
  decide +kernel
theorem c1004tlr_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tlr.values = true := by
  decide +kernel
theorem c1004tl_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1004tll c1004tlr (by decide +kernel) c1004tll_closed c1004tlr_closed
theorem c1004trl_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004trl.values = true := by
  decide +kernel
theorem c1004trr_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004trr.values = true := by
  decide +kernel
theorem c1004tr_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1004trl c1004trr (by decide +kernel) c1004trl_closed c1004trr_closed
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1004tl c1004tr (by decide +kernel) c1004tl_closed c1004tr_closed
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 573428457
noncomputable def c1005tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1005tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0b0fd0ff73fdc0f733d03c70f1cfc40fd
noncomputable def c1005tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c1005tll c1005tlr
noncomputable def c1005trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8fc200fb03e33083c23c080c2c30b3c2
noncomputable def c1005trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0ccc30f0f3c3cff80c303fb0fe0ffb0c3
noncomputable def c1005tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c1005trl c1005trr
noncomputable def c1005t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1005tl c1005tr
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1005t⟩
theorem c1005tll_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tll.values = true := by
  decide +kernel
theorem c1005tlr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tlr.values = true := by
  decide +kernel
theorem c1005tl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c1005tll c1005tlr (by decide +kernel) c1005tll_closed c1005tlr_closed
theorem c1005trl_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005trl.values = true := by
  decide +kernel
theorem c1005trr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005trr.values = true := by
  decide +kernel
theorem c1005tr_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c1005trl c1005trr (by decide +kernel) c1005trl_closed c1005trr_closed
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1005tl c1005tr (by decide +kernel) c1005tl_closed c1005tr_closed
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 765428457
noncomputable def c1006tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd330b03d03c70f103f4cccf330c0c00c0c30f033031
noncomputable def c1006tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff3ffcc3f333cfcf3cfcf03e03f8fc20f0b3c2ff0b0fe
noncomputable def c1006t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c1006tl c1006tr
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1006t⟩
theorem c1006tl_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tl.values = true := by
  decide +kernel
theorem c1006tr_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006tr.values = true := by
  decide +kernel
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c1006tl c1006tr (by decide +kernel) c1006tl_closed c1006tr_closed
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 1085428457
noncomputable def c1007tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd30ff40ff1300c400f1303f433cc03f300ff0000c330300c0303fcc
noncomputable def c1007tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff303ff8cffe0cfccc0fe00ff80fc233ff433c20ff08c3fe
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1007t⟩
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tl.values = true := by
  decide +kernel
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tr.values = true := by
  decide +kernel
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 1149428457
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fd03ff400f103fc4c0fd0cf303fcc000c330300c030c031
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc0ffe33ff833f3303f803fe0cf080fc20ff08c3fe
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 2) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 1213428457
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2c3c40fdc3f703100c0c3030300f1
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fcc3f3cfcc3fe3f080fec3fb3fe
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 1280788457
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf3f080cf0f080fdc3f73c203c4031c0c400c00c0c3030330f1
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 2560788457
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c70f100f403100c0c303033031
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033f3c2030b0c20f08fc2
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 3843988457
noncomputable def c1012t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf3f083c2cf0800e03f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1012t⟩
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  decide +kernel
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 3847188457
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf00380cfcf0b0fd0f08fc2c3c703103c4c0c00c0c3000c40fd
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 3859988457
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1c0c40f1c3c4c0c00c303030c3c0c
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cfff0800e033f3c203f70fd0f08fc2
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 3863188457
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf00380cfcf0b0fd0f08fc2c3c703103c4c0c00c0c3000c40fd
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 3875988457
noncomputable def c1016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf3f083c2cf0803e03f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1016t⟩
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  decide +kernel
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 3879188457
noncomputable def c1017tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd30c40f1c3c4c0c00c0c30f0c3031
noncomputable def c1017tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf0ffb3fe033cfc233f43c2cf0803e
noncomputable def c1017t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1017tl c1017tr
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1017t⟩
theorem c1017tl_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tl.values = true := by
  decide +kernel
theorem c1017tr_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017tr.values = true := by
  decide +kernel
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1017tl c1017tr (by decide +kernel) c1017tl_closed c1017tr_closed
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 3895188457
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf3f083c2cf0803e03f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 5184788457
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf003c0cf3f083c2cf0800303f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 5248788457
noncomputable def c1020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33c00f033cfc20f0b3c2000c0fd03c70f100c403030c0c0cc0c70fd
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1020t⟩
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  decide +kernel
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 5312788457
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33c00f033cfc20f0b3c2000f0fdc3c40fdc0c403030c0c0c03c4002
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 5376788457
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf003c0cf3f083c2cf0800303f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 5504788457
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf13033c0c00c303030c3031
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf000c00f033cfc2c3f43c2cf0bfc2
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 5568788457
noncomputable def c1024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33c00f033cfc20f0b3c2000c0fd03c70f100c403030c0c0cc0c70fd
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1024t⟩
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  decide +kernel
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 5632788457
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3030300f1
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033cfc2c0083c2cf08003
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 5696788457
noncomputable def c1026tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2c3c40fdc3f703100c0c3030300f1
noncomputable def c1026tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033cc033f08003c00c00f
noncomputable def c1026t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1026tl c1026tr
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1026t⟩
theorem c1026tl_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tl.values = true := by
  decide +kernel
theorem c1026tr_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026tr.values = true := by
  decide +kernel
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1026tl c1026tr (by decide +kernel) c1026tl_closed c1026tr_closed
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 5824788457
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf003c0cf3f083c2cf0803303f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 5952788457
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3030300f1
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033c0330f0b3c23f0b033
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 6016788457
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c2c3c40fdc3f703100c0c3030300f1
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033cc333f0bfc200cfc33
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 6144788457
noncomputable def c1030tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff10fc40f1c3c73f1f330c0c33300f000c0c30c3c3031
noncomputable def c1030tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33c00fff08033c03c3c2cf08cc203f70fdf308fc2
noncomputable def c1030t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1030tl c1030tr
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1030t⟩
theorem c1030tl_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tl.values = true := by
  decide +kernel
theorem c1030tr_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030tr.values = true := by
  decide +kernel
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1030tl c1030tr (by decide +kernel) c1030tl_closed c1030tr_closed
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 6208788457
noncomputable def c1031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30cf003c0cf3f083c2cf0803303f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1031t⟩
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  decide +kernel
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 6272788457
noncomputable def c1032tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f70f103f703100c0c3030300f1
noncomputable def c1032tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33c00f033cfc2c3083c2cf08033
noncomputable def c1032t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1032tl c1032tr
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1032t⟩
theorem c1032tl_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tl.values = true := by
  decide +kernel
theorem c1032tr_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032tr.values = true := by
  decide +kernel
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1032tl c1032tr (by decide +kernel) c1032tl_closed c1032tr_closed
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 6336788457
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f080fdc3f43c2c0c40f100c0c3030330f1
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf3c0cfc33c3cfcfccff303cf0f30fcc00f
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 7680788457
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c4c0f10cc33330c300c733300c0300330000c330300ccc3300c
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf3333f33c20033cc0cf333f403c2333c4c0fd033f433c2
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 2) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 10304788457
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fd303003100c0c300033031
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf030f0c3033f3c2cc08f020f08fc2
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 10368788457
noncomputable def c1036tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30020c0b0fd00f40fd000b03103c4c0c00c0c3000c70f1
noncomputable def c1036tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf030f0c3003f3c23f0b0c23c080c20f08003
noncomputable def c1036t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1036tl c1036tr
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1036t⟩
theorem c1036tl_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tl.values = true := by
  decide +kernel
theorem c1036tr_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036tr.values = true := by
  decide +kernel
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1036tl c1036tr (by decide +kernel) c1036tl_closed c1036tr_closed
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 10496788457
noncomputable def c1037tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30020c080fdc3f4002c0c40f100c0c3030330f1
noncomputable def c1037tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f0c3003c0cf3f080033c083c2cf080c3
noncomputable def c1037t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1037tl c1037tr
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1037t⟩
theorem c1037tl_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tl.values = true := by
  decide +kernel
theorem c1037tr_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037tr.values = true := by
  decide +kernel
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1037tl c1037tr (by decide +kernel) c1037tl_closed c1037tr_closed
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 10624788457
noncomputable def c1038tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd033c4ccf1003c7330c300c4c0f1cc03333300c0300330000c330300ccc0330c
noncomputable def c1038tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccf3033c0ccf3330cc0c30330c00cfccf0803c20cf083302333f40302ccc0800c3
noncomputable def c1038t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c1038tl c1038tr
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c1038t⟩
theorem c1038tl_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tl.values = true := by
  decide +kernel
theorem c1038tr_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038tr.values = true := by
  decide +kernel
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 2) c1038t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c1038tl c1038tr (by decide +kernel) c1038tl_closed c1038tr_closed
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 10752788457
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302c3c40fdc3f703100c0c3030300f1
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f0c3033cfc23c083c2cf080c3
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 10816788457
noncomputable def c1040tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3031ccc4f0c3330fcc33c0ff000c0c303cc0c0c
noncomputable def c1040tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x300230083fdcff4002ccf40fdc3c73f1c0f70fd
noncomputable def c1040tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1040tll c1040tlr
noncomputable def c1040trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303cc0c003c00cc030f0b3c2cc08f023308fc2
noncomputable def c1040trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f30f033f0cfcf0c00f030f0c30f0f00f
noncomputable def c1040tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c1040trl c1040trr
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1040t⟩
theorem c1040tll_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tll.values = true := by
  decide +kernel
theorem c1040tlr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tlr.values = true := by
  decide +kernel
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1040tll c1040tlr (by decide +kernel) c1040tll_closed c1040tlr_closed
theorem c1040trl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040trl.values = true := by
  decide +kernel
theorem c1040trr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040trr.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c1040trl c1040trr (by decide +kernel) c1040trl_closed c1040trr_closed
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 10944788457
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302c3c40fdc3f703100c0c3030300f1
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f0f3033cfc23c083c2cf080f3
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 11264788457
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcffd30ff40ffd03fc4c031003c4c0fd0cf303ff00c03033f0000c3303003fc03fcc
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfcf30f3c0fcf3033c0ff333fcc03cf00fcc3fc2303cc33c203c083f0203f08c3f3
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 2) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 11328788457
noncomputable def c1043tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1f33303103c7c0c00c0c303030ccc
noncomputable def c1043tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f703d03f4ff1f3c43f1cfc7ff1
noncomputable def c1043tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c1043tll c1043tlr
noncomputable def c1043trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf08cc2f308f02f008302cc0bf02
noncomputable def c1043trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033c0f33f0bfc2c0cf0f3
noncomputable def c1043tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1043trl c1043trr
noncomputable def c1043t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c1043tl c1043tr
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1043t⟩
theorem c1043tll_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tll.values = true := by
  decide +kernel
theorem c1043tlr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tlr.values = true := by
  decide +kernel
theorem c1043tl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c1043tll c1043tlr (by decide +kernel) c1043tll_closed c1043tlr_closed
theorem c1043trl_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043trl.values = true := by
  decide +kernel
theorem c1043trr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043trr.values = true := by
  decide +kernel
theorem c1043tr_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1043trl c1043trr (by decide +kernel) c1043trl_closed c1043trr_closed
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c1043tl c1043tr (by decide +kernel) c1043tl_closed c1043tr_closed
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 11392788457
noncomputable def c1044tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x302c3c40fdc3f703100c0c3030300f1
noncomputable def c1044tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f0f3033cfc23c083c2cf080f3
noncomputable def c1044t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13058) c1044tl c1044tr
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1044t⟩
theorem c1044tl_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tl.values = true := by
  decide +kernel
theorem c1044tr_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044tr.values = true := by
  decide +kernel
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13058) c1044tl c1044tr (by decide +kernel) c1044tl_closed c1044tr_closed
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 11456788457
noncomputable def c1045tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33023c080fdc3f4302c0c40f100c0c3030330f1
noncomputable def c1045tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3cff3033f0cfc3cc3f3cf08fc203cf3f3
noncomputable def c1045t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1045tl c1045tr
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c1045t⟩
theorem c1045tl_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tl.values = true := by
  decide +kernel
theorem c1045tr_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045tr.values = true := by
  decide +kernel
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1045tl c1045tr (by decide +kernel) c1045tl_closed c1045tr_closed
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 11584788457
noncomputable def c1046tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccc3033c0c33300f000c303030c30f0
noncomputable def c1046tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc73f13fc7cf103c70f133c43f1
noncomputable def c1046tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1046tll c1046tlr
noncomputable def c1046trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff0b3c23f0bcc203f70fd33083c2
noncomputable def c1046trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f00f033cf03f00c303cc0ff03
noncomputable def c1046tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3075) c1046trl c1046trr
noncomputable def c1046t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c1046tl c1046tr
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1046t⟩
theorem c1046tll_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tll.values = true := by
  decide +kernel
theorem c1046tlr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tlr.values = true := by
  decide +kernel
theorem c1046tl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1046tll c1046tlr (by decide +kernel) c1046tll_closed c1046tlr_closed
theorem c1046trl_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046trl.values = true := by
  decide +kernel
theorem c1046trr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046trr.values = true := by
  decide +kernel
theorem c1046tr_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3075) c1046trl c1046trr (by decide +kernel) c1046trl_closed c1046trr_closed
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c1046tl c1046tr (by decide +kernel) c1046tl_closed c1046tr_closed
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 11648788457
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc33cf03033c303cf08fc2cc0f0fdc3c40fdc0c403030c0c0c03c43c2
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 11712788457
noncomputable def c1048tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2c3080fdc3f4002c0c40f100c0c3030330f1
noncomputable def c1048tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cf03003c0cfc00c303cf08fc2000f303
noncomputable def c1048t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1048tl c1048tr
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1048t⟩
theorem c1048tl_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tl.values = true := by
  decide +kernel
theorem c1048tr_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048tr.values = true := by
  decide +kernel
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1048tl c1048tr (by decide +kernel) c1048tl_closed c1048tr_closed
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 11776788457
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf080fdc3f43c2c0c40f100c0c3030330f1
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33f0c3003c0cfcc0cf03000f0030c0c0c3
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 11904788457
noncomputable def c1050tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c030f0cc3c03cf0cf0c33330000c33030030c33f30
noncomputable def c1050tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc4c031330c403310c0300c0cccfc03ff0cffc03c0c
noncomputable def c1050tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13296) c1050tll c1050tlr
noncomputable def c1050trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f080ffd33ff433c2333f403fd33cc400f1303f4c3fd
noncomputable def c1050trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3cc0cf0cc0c0f030fc0ccccf
noncomputable def c1050tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16322) c1050trl c1050trr
noncomputable def c1050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c1050tl c1050tr
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1050t⟩
theorem c1050tll_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tll.values = true := by
  decide +kernel
theorem c1050tlr_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tlr.values = true := by
  decide +kernel
theorem c1050tl_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13296) c1050tll c1050tlr (by decide +kernel) c1050tll_closed c1050tlr_closed
theorem c1050trl_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050trl.values = true := by
  decide +kernel
theorem c1050trr_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050trr.values = true := by
  decide +kernel
theorem c1050tr_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16322) c1050trl c1050trr (by decide +kernel) c1050trl_closed c1050trr_closed
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 2) c1050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c1050tl c1050tr (by decide +kernel) c1050tl_closed c1050tr_closed
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 11968788457
noncomputable def c1051tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0cf3c333300fcc33f300f0c33c30000c03030cc0c03330
noncomputable def c1051tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4cc3130cc4cf31000c4c031cffc0300c0f0300c31
noncomputable def c1051tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c1051tll c1051tlr
noncomputable def c1051trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc20000c00c200f0833c2333f4c3fd003f4c0fd033f4cffd
noncomputable def c1051trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f3c0ccf3333cc3cf0303c00cf0cc0c3f030003cc0cf
noncomputable def c1051tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 771) c1051trl c1051trr
noncomputable def c1051t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3133) c1051tl c1051tr
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c1051t⟩
theorem c1051tll_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tll.values = true := by
  decide +kernel
theorem c1051tlr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tlr.values = true := by
  decide +kernel
theorem c1051tl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c1051tll c1051tlr (by decide +kernel) c1051tll_closed c1051tlr_closed
theorem c1051trl_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trl.values = true := by
  decide +kernel
theorem c1051trr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051trr.values = true := by
  decide +kernel
theorem c1051tr_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 771) c1051trl c1051trr (by decide +kernel) c1051trl_closed c1051trr_closed
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3133) c1051tl c1051tr (by decide +kernel) c1051tl_closed c1051tr_closed
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
noncomputable def c1052M : Machine 4 := unpackMachine4 12096788457
noncomputable def c1052tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcc3030f0c3330cf000c0c303cc0ff0
noncomputable def c1052tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3f733d03f73f1ccc40f1c3c703d
noncomputable def c1052tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c1052tll c1052tlr
noncomputable def c1052trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303000f003300f3c2cff4cc20f08fc2
noncomputable def c1052trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf3f0cf0f3f30f3c0c00fc03c0cf
noncomputable def c1052tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13059) c1052trl c1052trr
noncomputable def c1052t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c1052tl c1052tr
noncomputable def c1052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c1052t⟩
theorem c1052tll_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tll.values = true := by
  decide +kernel
theorem c1052tlr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tlr.values = true := by
  decide +kernel
theorem c1052tl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c1052tll c1052tlr (by decide +kernel) c1052tll_closed c1052tlr_closed
theorem c1052trl_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052trl.values = true := by
  decide +kernel
theorem c1052trr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052trr.values = true := by
  decide +kernel
theorem c1052tr_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13059) c1052trl c1052trr (by decide +kernel) c1052trl_closed c1052trr_closed
theorem c1052t_closed : every (GhostNGram.checkLocal c1052M c1052S 1) c1052t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c1052tl c1052tr (by decide +kernel) c1052tl_closed c1052tr_closed
noncomputable def c1052 : VerifiedNonhalting4 := ⟨c1052M,
  GhostNGram.check_neverHalts c1052M c1052S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1052t_closed)⟩
noncomputable def c1053M : Machine 4 := unpackMachine4 12288788457
noncomputable def c1053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f70f133c7cf1f03303100c0c3030300f1
noncomputable def c1053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cf33fccc0cfff083330f0b3c23f0b333
noncomputable def c1053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c1053tl c1053tr
noncomputable def c1053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1053t⟩
theorem c1053tl_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tl.values = true := by
  decide +kernel
theorem c1053tr_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053tr.values = true := by
  decide +kernel
theorem c1053t_closed : every (GhostNGram.checkLocal c1053M c1053S 1) c1053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c1053tl c1053tr (by decide +kernel) c1053tl_closed c1053tr_closed
noncomputable def c1053 : VerifiedNonhalting4 := ⟨c1053M,
  GhostNGram.check_neverHalts c1053M c1053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1053t_closed)⟩
noncomputable def c1054M : Machine 4 := unpackMachine4 12352788457
noncomputable def c1054tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc20f0bc02c3f4c0233080f1c3c4c0c00c0c30c0c40fd
noncomputable def c1054tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f0cf3ccff33c03fc330ccf0333f0bfc230cf333
noncomputable def c1054t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c1054tl c1054tr
noncomputable def c1054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1054t⟩
theorem c1054tl_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tl.values = true := by
  decide +kernel
theorem c1054tr_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054tr.values = true := by
  decide +kernel
theorem c1054t_closed : every (GhostNGram.checkLocal c1054M c1054S 1) c1054t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c1054tl c1054tr (by decide +kernel) c1054tl_closed c1054tr_closed
noncomputable def c1054 : VerifiedNonhalting4 := ⟨c1054M,
  GhostNGram.check_neverHalts c1054M c1054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1054t_closed)⟩
noncomputable def c1055M : Machine 4 := unpackMachine4 12416788457
noncomputable def c1055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0333f083c2cf0bfc203f40f1c3c4c0c00c0c30c0c70fd
noncomputable def c1055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33cc0f003f00ff03ff3333cf333f0cc3333ccfcf3
noncomputable def c1055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c1055tl c1055tr
noncomputable def c1055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1055t⟩
theorem c1055tl_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tl.values = true := by
  decide +kernel
theorem c1055tr_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055tr.values = true := by
  decide +kernel
theorem c1055t_closed : every (GhostNGram.checkLocal c1055M c1055S 1) c1055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c1055tl c1055tr (by decide +kernel) c1055tl_closed c1055tr_closed
noncomputable def c1055 : VerifiedNonhalting4 := ⟨c1055M,
  GhostNGram.check_neverHalts c1055M c1055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1055t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part144
