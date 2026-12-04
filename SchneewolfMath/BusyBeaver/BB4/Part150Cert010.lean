import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part150
noncomputable def c824M : Machine 4 := unpackMachine4 23071628657
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f4f3fd00fc4f03d3ccf43cfc3c0c4303c000c3f0300c3f000f1
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33f3ccfc3cceff338f03ffc03830cefc3c80cf2ff3cbf0ce
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0xf0c0), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 2) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 2) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 23071788657
noncomputable def c825t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf03f00cfff00e00fc80ff20c33800f13c3f4303c000c3f0303c0c40cf2
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c825t⟩
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 2) c825t.values = true := by
  decide +kernel
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 24732908657
noncomputable def c826tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1130ca0405480037952a6ba9b6f1005480002810000000ca04002b62648c2a6ad8b6f10000362618000000000600a928000180000a0001230a9aaa6dbc4
noncomputable def c826tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2b7caa6dd46adf3a9b751935beb53cb52a5e000143ab7cb62dd464d6e054f2d535bab53cb5015336c6a6535bc5b1cb54d6f36c72d535bb753cb5
noncomputable def c826tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22755875481) c826tll c826tlr
noncomputable def c826trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2a6d897000b36c5a9c00045b1303000136c4c0c000362d897adf2ad6b53ab7cb75ad4eadf2056b53ab7cc5bad4eadf336eb53ab7ceb5ad4e
noncomputable def c826trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x135bb75a9e74d6fad6a79d35bc5ba9e74d6f36ea79d35bab5a9e72a6add4db7ca9aeb536df0152002a6fc054ea6d8d72a6aad4db7d35b815a9e7
noncomputable def c826tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672478887) c826trl c826trr
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2988357758286) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x35ad375a56b536ea2dd015ad6a6dd4d5a981539b6316c7536aa6d6c5a0029b130000), (unpackWindows 5 3 5 0x26b72a6a02a40028000), c826t⟩
theorem c826tll_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tll.values = true := by
  decide +kernel
theorem c826tlr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tlr.values = true := by
  decide +kernel
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22755875481) c826tll c826tlr (by decide +kernel) c826tll_closed c826tlr_closed
theorem c826trl_closed : every (GhostNGram.checkLocal c826M c826S 2) c826trl.values = true := by
  decide +kernel
theorem c826trr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826trr.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672478887) c826trl c826trr (by decide +kernel) c826trl_closed c826trr_closed
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 2) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2988357758286) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 24796908657
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0fd00ff40f313c0c40331003c433f00ffc030f0000c3f0300f3c0303c
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc03ff3c0fc033f03cfc3fce0330c3ccefc03830ce0cf380fc3
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 2) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 2) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 25052908657
noncomputable def c828t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3fc03fffc0380ff33c0fcf031003c4303c000c3f0300cff0f0fd
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c828t⟩
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 2) c828t.values = true := by
  decide +kernel
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 25116908657
noncomputable def c829tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0c4303c0f0f0f031fccc3f0f0000c3f030ff0c3fcf0
noncomputable def c829tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00e0cff4f3fd3c0383cfd003c430fd3c3f4fcfd
noncomputable def c829tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c829tll c829tlr
noncomputable def c829trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0fffcce00fcc0ff33c33bf0ceff038f30efcc38fcce
noncomputable def c829trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff0c3fc0cff0f3fcf33f0f0fcfc3f0ccfc00ff
noncomputable def c829tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61503) c829trl c829trr
noncomputable def c829t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64526) c829tl c829tr
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 3 3 2 0xf0c0), c829t⟩
theorem c829tll_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tll.values = true := by
  decide +kernel
theorem c829tlr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tlr.values = true := by
  decide +kernel
theorem c829tl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c829tll c829tlr (by decide +kernel) c829tll_closed c829tlr_closed
theorem c829trl_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trl.values = true := by
  decide +kernel
theorem c829trr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829trr.values = true := by
  decide +kernel
theorem c829tr_closed : every (GhostNGram.checkLocal c829M c829S 2) c829tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61503) c829trl c829trr (by decide +kernel) c829trl_closed c829trr_closed
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 2) c829t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64526) c829tl c829tr (by decide +kernel) c829tl_closed c829tr_closed
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 25372908657
noncomputable def c830tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc3fcf0fcfc00ff0fccc3ff30000c3f030ff0c3f0f0
noncomputable def c830tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff13ccc4ff31003c4f0310f0f033fc0fff0fc31
noncomputable def c830tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c830tll c830tlr
noncomputable def c830trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccefcc3bff0efc33bf00e3f3f4f3fd3fff7fc0e
noncomputable def c830trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3fcfc30ff0f3fcfc3ffff380ff33c0fcf33f
noncomputable def c830tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c830trl c830trr
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c830t⟩
theorem c830tll_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tll.values = true := by
  decide +kernel
theorem c830tlr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tlr.values = true := by
  decide +kernel
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c830tll c830tlr (by decide +kernel) c830tll_closed c830tlr_closed
theorem c830trl_closed : every (GhostNGram.checkLocal c830M c830S 2) c830trl.values = true := by
  decide +kernel
theorem c830trr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830trr.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 2) c830tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c830trl c830trr (by decide +kernel) c830trl_closed c830trr_closed
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 2) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 25436908657
noncomputable def c831tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff0fc3c3fcf0fcfc3f330000c3f030ff0c3ff30
noncomputable def c831tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff13ccc4ff31003c4f0310f0f033fc0fff0fc31
noncomputable def c831tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c831tll c831tlr
noncomputable def c831trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccefcc3bff0efc33bf00e3f3f4f3fd3fff7fc0e
noncomputable def c831trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ff3fcfc30ff0f3fcfc3ffff380ff33c0fcf33f
noncomputable def c831tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c831trl c831trr
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c831t⟩
theorem c831tll_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tll.values = true := by
  decide +kernel
theorem c831tlr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tlr.values = true := by
  decide +kernel
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c831tll c831tlr (by decide +kernel) c831tll_closed c831tlr_closed
theorem c831trl_closed : every (GhostNGram.checkLocal c831M c831S 2) c831trl.values = true := by
  decide +kernel
theorem c831trr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831trr.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 2) c831tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c831trl c831trr (by decide +kernel) c831trl_closed c831trr_closed
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 2) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 1066348657
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f7c3103c7cf000c3c3033c0c3c
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cccfef3fbc020ff4ffdfff7c3e
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 23083148657
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3f8c3f03f8c3ef0f8cfef3f40f133f4c3c00c3c30f0c7c02
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 23084748657
noncomputable def c834t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffffe33fc3fe33fbcfe3ffbc3233f7cfdf0c4030f0c0c3c03c7c3e
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c834t⟩
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  decide +kernel
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 23660908657
noncomputable def c835t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3f80fe33fbc03f3f40f133f4c3c00c3c30f0c7c3e
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c835t⟩
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  decide +kernel
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 8940908657
noncomputable def c836tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0c4f3cfcf3c3c00c3c3030f033c
noncomputable def c836tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333fcfd33c7cf133f7c3e
noncomputable def c836t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c836tl c836tr
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c836t⟩
theorem c836tl_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tl.values = true := by
  decide +kernel
theorem c836tr_closed : every (GhostNGram.checkLocal c836M c836S 1) c836tr.values = true := by
  decide +kernel
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c836tl c836tr (by decide +kernel) c836tl_closed c836tr_closed
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 21740908657
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfff0f8cfdf3f7c33f0c4ffcfff0c3c00c3c300ff00f1
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 23020908657
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f7c3100c3c3030f00f1
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffcfefff7c3e33fbc33
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 24300908657
noncomputable def c839t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc33f3f40f133f4c3c00c3c30f0c7c3e
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c839t⟩
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 1) c839t.values = true := by
  decide +kernel
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 1075948657
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf0c7cfc0ff0ffcf3c0c3c00c3c3033c0cfc
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfec0cfc02f0f8cfe0ff4ffdf0f4cfdf3f7ffd
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 10292748657
noncomputable def c841tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7cfcf0c40f130f00fc00c3c3003c0cfc
noncomputable def c841tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30fbc3e303fc02f0f4cfdf3f403e
noncomputable def c841t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c841tl c841tr
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c841t⟩
theorem c841tl_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tl.values = true := by
  decide +kernel
theorem c841tr_closed : every (GhostNGram.checkLocal c841M c841S 1) c841tr.values = true := by
  decide +kernel
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 1) c841t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c841tl c841tr (by decide +kernel) c841tl_closed c841tr_closed
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 23092748657
noncomputable def c842tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13ff3ffcf0c4cfcf3f03f000c3c3030f03fc
noncomputable def c842tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f33fbcfefffbc02f0f8ffd33f7cfdfff40fe
noncomputable def c842t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c842tl c842tr
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c842t⟩
theorem c842tl_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tl.values = true := by
  decide +kernel
theorem c842tr_closed : every (GhostNGram.checkLocal c842M c842S 1) c842tr.values = true := by
  decide +kernel
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c842tl c842tr (by decide +kernel) c842tl_closed c842tr_closed
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 565548657
noncomputable def c843t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cc3ef0fbcfdf0f4cfdf0c80f1f3f3c3103f0030f0c0c3c33f0c3d
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c843t⟩
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  decide +kernel
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 1205548657
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c310ff0ffcfff0cfc00c3c3030f3cfc
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccfef3fbc32f0f4cfdf3f7c3e
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 10294348657
noncomputable def c845tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c845tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc40f1f3c43f1fff3c3133f3cfc3ff3f31
noncomputable def c845tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 252) c845tll c845tlr
noncomputable def c845trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cbffdf0cbf3233f7cfdf0f4f3dfcf4ffd
noncomputable def c845trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3cccff33cfcffcfbcfef0f833e3cfbffe
noncomputable def c845tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16370) c845trl c845trr
noncomputable def c845t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c845tl c845tr
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c845t⟩
theorem c845tll_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tll.values = true := by
  decide +kernel
theorem c845tlr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tlr.values = true := by
  decide +kernel
theorem c845tl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 252) c845tll c845tlr (by decide +kernel) c845tll_closed c845tlr_closed
theorem c845trl_closed : every (GhostNGram.checkLocal c845M c845S 1) c845trl.values = true := by
  decide +kernel
theorem c845trr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845trr.values = true := by
  decide +kernel
theorem c845tr_closed : every (GhostNGram.checkLocal c845M c845S 1) c845tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16370) c845trl c845trr (by decide +kernel) c845trl_closed c845trr_closed
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c845tl c845tr (by decide +kernel) c845tl_closed c845tr_closed
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 23094348657
noncomputable def c846tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c43f13ff3ffcf0c4cfcf3f03f000c3c3030f03fc
noncomputable def c846tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff0ff8ffefffbc32f0f8ffd33f7cfdfff7cfe
noncomputable def c846t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c846tl c846tr
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c846t⟩
theorem c846tl_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tl.values = true := by
  decide +kernel
theorem c846tr_closed : every (GhostNGram.checkLocal c846M c846S 1) c846tr.values = true := by
  decide +kernel
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c846tl c846tr (by decide +kernel) c846tl_closed c846tr_closed
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 7738348657
noncomputable def c847tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xb36f135005480002812a7e0dceed0a9fcf73bb4000b16f13500004dbca982a7f36c6ed0002800048c00000000600a928000180000116f2a60a9f8173bb4
noncomputable def c847tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x54ae6dff10153b9b7fc53fbae7bccd4fefb9ef334054b62dff14fefb9b73153fb800bccd0000de54a0405480037954feeb9b73153fb801bccd
noncomputable def c847tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c847tll c847tlr
noncomputable def c847trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x152002e6f8a9f83736defdf205cf6dbf7c8373db6fdf33dcf6d8002cdb16a6000a05cda98000362d896000136c4c08a97800058e0000b9b625bf7c8000dae
noncomputable def c847trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32e6de47000db9b791ff7ccf73dee0153b9b63f8003362de47fdf200037bbf7c8173dee4fee006e7993fbae7b9e64fefb9ee79bf7c8373dee
noncomputable def c847tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730093532894) c847trl c847trr
noncomputable def c847t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73077506) c847tl c847tr
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x26de45bcdcf6b9ec00dcf7306e605ce6d8ee6d5cdad8b40058000), (unpackWindows 5 3 5 0x153f4fee02a40028000), c847t⟩
theorem c847tll_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tll.values = true := by
  decide +kernel
theorem c847tlr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tlr.values = true := by
  decide +kernel
theorem c847tl_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c847tll c847tlr (by decide +kernel) c847tll_closed c847tlr_closed
theorem c847trl_closed : every (GhostNGram.checkLocal c847M c847S 2) c847trl.values = true := by
  decide +kernel
theorem c847trr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847trr.values = true := by
  decide +kernel
theorem c847tr_closed : every (GhostNGram.checkLocal c847M c847S 2) c847tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730093532894) c847trl c847trr (by decide +kernel) c847trl_closed c847trr_closed
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 2) c847t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73077506) c847tl c847tr (by decide +kernel) c847tl_closed c847tr_closed
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 14138348657
noncomputable def c848tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x2a5e000163a9db801bccd000136c4c0a9db800bccd0152000de54ddb800bccd376e006f334054800028101ba0dceed014e8373bb401ba05ceed000000001802a4a0000600002800048c053a05ceed00000003281
noncomputable def c848tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x29b9b7bfc0036e6dec70028b9b7bfc00a6e6dff6edf200037b80036e6dff6000cb9b7b1cddb801b9e601ba0dcdb7814e83736de0152002e6f80004dbfa1a000a05cda9bb7c8000dae000136fe94a9db801b9e6
noncomputable def c848t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48683158) c848tl c848tr
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x6c1b98173dcdab9b40058000), (unpackWindows 9 3 5 0x29d01bb4edcddb8014015200180028000), c848t⟩
theorem c848tl_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tl.values = true := by
  decide +kernel
theorem c848tr_closed : every (GhostNGram.checkLocal c848M c848S 2) c848tr.values = true := by
  decide +kernel
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 2) c848t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48683158) c848tl c848tr (by decide +kernel) c848tl_closed c848tr_closed
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 15418348657
noncomputable def c849tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc23c0f8f0fd0cff43ffd3c0c400f1000c3f0300c0f030fd
noncomputable def c849tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc3ffe3fff803ff0cff8f3fe0c3f8f0fe00ff80ffe
noncomputable def c849t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c849tl c849tr
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c849t⟩
theorem c849tl_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tl.values = true := by
  decide +kernel
theorem c849tr_closed : every (GhostNGram.checkLocal c849M c849S 2) c849tr.values = true := by
  decide +kernel
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 2) c849t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c849tl c849tr (by decide +kernel) c849tl_closed c849tr_closed
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 16698348657
noncomputable def c850tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3e33f7cfd0f0bc3100c3c3030f00f1
noncomputable def c850tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffffe03fc3fe03f8cfef3f8ffe
noncomputable def c850t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c850tl c850tr
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c850t⟩
theorem c850tl_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tl.values = true := by
  decide +kernel
theorem c850tr_closed : every (GhostNGram.checkLocal c850M c850S 1) c850tr.values = true := by
  decide +kernel
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c850tl c850tr (by decide +kernel) c850tl_closed c850tr_closed
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 20538348657
noncomputable def c851tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff4fffd003c40ff13c3f433fc0fff00ff0000c3f0300c0f0f031
noncomputable def c851tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffc0fff0fff8fffeffff8f3fefcffbf0fefc0f8f0fe0cff80ffe
noncomputable def c851t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c851tl c851tr
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c851t⟩
theorem c851tl_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tl.values = true := by
  decide +kernel
theorem c851tr_closed : every (GhostNGram.checkLocal c851M c851S 2) c851tr.values = true := by
  decide +kernel
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 2) c851t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c851tl c851tr (by decide +kernel) c851tl_closed c851tr_closed
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 21818348657
noncomputable def c852tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fff40fc203fc4f0fd3cff43ffc3c0c4303c000c3f0300cff000f1
noncomputable def c852tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff03ffc3ffe3fffbfffe3cffbf3fe3c3fbf0fe0cff80ffe
noncomputable def c852t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c852tl c852tr
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c852t⟩
theorem c852tl_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tl.values = true := by
  decide +kernel
theorem c852tr_closed : every (GhostNGram.checkLocal c852M c852S 2) c852tr.values = true := by
  decide +kernel
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 2) c852t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c852tl c852tr (by decide +kernel) c852tl_closed c852tr_closed
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 123148657
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3f4f3fd3c0c400f103fc4303c0cff003f0000c3f03003fc03ffc
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff80f0303ff83ffe3fff833fe3cff8f0fe03f0bf03efc3fbf3fe
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65533) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 2) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 2) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65533) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 187148657
noncomputable def c854tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xab8800068e001157cefe400055f330245f2ded76f400455f3b9945f206d76f517cf7b5dbd0000000ca0408bf6afccc01560000a04002800058c00000000600ab28000180022edabf3300558003895
noncomputable def c854tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x3e7e40345f3def6bb80003e6640345f206f6bb808bb7b57e6022fded5f9917cb7bdaeebe77def7b5af9d81bded6be76def7b58055800dac6000157cfc8800281b57aebe760037b5800476af9de
noncomputable def c854t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 57342358) c854tl c854tr
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1def5bde81bdef6aded40dad5f3ed5edabc0068000), (unpackWindows 6 3 5 0x117c8117015600200028000), c854t⟩
theorem c854tl_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tl.values = true := by
  decide +kernel
theorem c854tr_closed : every (GhostNGram.checkLocal c854M c854S 2) c854tr.values = true := by
  decide +kernel
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 2) c854t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 57342358) c854tl c854tr (by decide +kernel) c854tl_closed c854tr_closed
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 251148657
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0cffefffbcfef0f8cfe0ff80c233f7cfdf0c4030f0c0c3c03c43c2
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 443148657
noncomputable def c856tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c4f0fd3f0c43c3c3c0c4ff31fffc3ff30fcfc00c30000c3f030ff0c0303c
noncomputable def c856tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff80f030fffbf3fe03ff8fffe3f3fbff3e3c3fbf03e3fff40fc2ff0f833fe
noncomputable def c856t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c856tl c856tr
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c856t⟩
theorem c856tl_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tl.values = true := by
  decide +kernel
theorem c856tr_closed : every (GhostNGram.checkLocal c856M c856S 2) c856tr.values = true := by
  decide +kernel
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 2) c856t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c856tl c856tr (by decide +kernel) c856tl_closed c856tr_closed
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 507148657
noncomputable def c857tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfd030c400f13c3f4303c000c3f0300fcc0f031
noncomputable def c857tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c33fe03ff8f0fe03f0bf03e0fcf80cfe
noncomputable def c857t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c857tl c857tr
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c857t⟩
theorem c857tl_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tl.values = true := by
  decide +kernel
theorem c857tr_closed : every (GhostNGram.checkLocal c857M c857S 2) c857tr.values = true := by
  decide +kernel
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 2) c857t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c857tl c857tr (by decide +kernel) c857tl_closed c857tr_closed
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 571148657
noncomputable def c858tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfffd3c3f4fcfd3fcc4f0313f0c400f10c0f3f3f0fffc3fc30000c3f030ffcc03c3c
noncomputable def c858tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf03ffff800030fffbf3fe03ff8fffe3f3fbff3e3c3fbf03e030080fc2ff0f833fe
noncomputable def c858t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 2) c858tl c858tr
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c858t⟩
theorem c858tl_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tl.values = true := by
  decide +kernel
theorem c858tr_closed : every (GhostNGram.checkLocal c858M c858S 2) c858tr.values = true := by
  decide +kernel
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 2) c858t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 2) c858tl c858tr (by decide +kernel) c858tl_closed c858tr_closed
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 635148657
noncomputable def c859tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfffd3c3f4fcfd3fcc4f0313f0c400f10c0f3f3f0fffc3fc30000c3f030ffcc03c3c
noncomputable def c859tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x300c0f03ffff83ffe3fff80003fcff8fcfe0cffbff3efc0fbfc3e3c3f80ffe
noncomputable def c859t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c859tl c859tr
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c859t⟩
theorem c859tl_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tl.values = true := by
  decide +kernel
theorem c859tr_closed : every (GhostNGram.checkLocal c859M c859S 2) c859tr.values = true := by
  decide +kernel
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 2) c859t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c859tl c859tr (by decide +kernel) c859tl_closed c859tr_closed
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 763148657
noncomputable def c860tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0c40f133f4ff000c3c3033c0c3c
noncomputable def c860tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccffefffbcfe0f0bc3e33f83fe
noncomputable def c860t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c860tl c860tr
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c860t⟩
theorem c860tl_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tl.values = true := by
  decide +kernel
theorem c860tr_closed : every (GhostNGram.checkLocal c860M c860S 1) c860tr.values = true := by
  decide +kernel
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c860tl c860tr (by decide +kernel) c860tl_closed c860tr_closed
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 827148657
noncomputable def c861tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4d5f3b990012f9fee6405580002810000000ca040558003895026edabf33009bf6afccc00000000600ab28000180000a000163009bd5f3cfc
noncomputable def c861tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x55f3fa6000a06d5eb80003e7f3022ae20001a3800036af9964df2dabf73537cf6afdcd4df2ded76f537cd7b5dbd4df3ded76f400055f3302
noncomputable def c861tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1339092065725) c861tll c861tlr
noncomputable def c861trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f9dd7bded6be77def7b5af9db6bded6be77daf7b5af9db7bded601560036b1af9d800ded6be76ded7afaf9dd7b5ebebe77ded7afaf9d81bded6
noncomputable def c861trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3e6648300013f9920d37cb7bdaee4df35ef6bb937cf7bdaee4df206f6bb937cb6bdaee026eded5f9809bd7b57e6026fded5f9937cf6bdaee
noncomputable def c861tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1332410846) c861trl c861trr
noncomputable def c861t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3272095784638) c861tl c861tr
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0x7cffdef6bdeb7bded7adaf40def7b5af6aded40dad5f3ed5edabc0068000), (unpackWindows 6 3 5 0x137c8137015600240028000), c861t⟩
theorem c861tll_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tll.values = true := by
  decide +kernel
theorem c861tlr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tlr.values = true := by
  decide +kernel
theorem c861tl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1339092065725) c861tll c861tlr (by decide +kernel) c861tll_closed c861tlr_closed
theorem c861trl_closed : every (GhostNGram.checkLocal c861M c861S 2) c861trl.values = true := by
  decide +kernel
theorem c861trr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861trr.values = true := by
  decide +kernel
theorem c861tr_closed : every (GhostNGram.checkLocal c861M c861S 2) c861tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1332410846) c861trl c861trr (by decide +kernel) c861trl_closed c861trr_closed
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 2) c861t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3272095784638) c861tl c861tr (by decide +kernel) c861tl_closed c861tr_closed
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 1147148657
noncomputable def c862tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x156000e25405fcdf3b9901560000a04000000328100013324a04bfbbe6fccc2feedabf330002800058c00000000600ab28000180000af99be90bfbf6afccc
noncomputable def c862tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x3e6f9960000dabe6580004df3302000157ccc08ab8800068efdf2ded76f7f7cbfb5dbdfdf337cf6f7f7cd5f3dbdfdf206d76f7f7cf7b5dbd
noncomputable def c862tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25725713305) c862tll c862tlr
noncomputable def c862trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2f9dbfbded6be77def7b5af9dcdfded6be7757f7b5af9db7bded6be77dabfb3af9d800ded601560036b1af9dbe6fecebe76dabfb3af9d81bded6
noncomputable def c862trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2d5f37fe0000f99920ff7cb7bdaeefdf2fef6bbbf7cf7bdaeefdf206f6bbbf7ccdfdaee2feeded5f98bfbbfb57e62fefded5f9bf7cd5fdaee
noncomputable def c862tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 25760037342) c862trl c862trr
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672880558) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 18 3 5 0x3bdebfbd6f7b57f66fe81bdef6afed5bda81b5abe737cfb57b6af7cde0035f330000), (unpackWindows 6 3 5 0x5ffef92fee02ac0028000), c862t⟩
theorem c862tll_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tll.values = true := by
  decide +kernel
theorem c862tlr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tlr.values = true := by
  decide +kernel
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25725713305) c862tll c862tlr (by decide +kernel) c862tll_closed c862tlr_closed
theorem c862trl_closed : every (GhostNGram.checkLocal c862M c862S 2) c862trl.values = true := by
  decide +kernel
theorem c862trr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862trr.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 2) c862tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 25760037342) c862trl c862trr (by decide +kernel) c862trl_closed c862trr_closed
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 2) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672880558) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 1211148657
noncomputable def c863t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccc0f330cffbf03e3c3f80ffe0330800f13c3f4303c000c3f0303c0c40fc2
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c863t⟩
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 2) c863t.values = true := by
  decide +kernel
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 1275148657
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff3033cc03f303ff8f0fe0cff80f3303f0800f13c3f4303c000c3f0303c0c7f03e
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 2) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 7739948657
noncomputable def c865tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2bfb8173cb50000000ca040548003795057fb9b6f1015fef73bb4057eb9b6f100548000281057e0dceed0000363ca9c057e05ceed0002800048c00000000600a928000180000136f2a7015faf73bb4
noncomputable def c865tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x136c4e08a97800058e002b36c7fc400aae6dff1002bb9b7fc4000362d382afeebdef336bfb817bccdafee0def336bfb800bccdafeebdcf2d6bfbef73cb5afee006f336bfbef7bccd
noncomputable def c865tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3022452636853) c865tll c865tlr
noncomputable def c865trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x57fbdcdb7abfb801b9e6057e0dcdb7bf7cef7bdce000136c5b5815faf736defdf20def73bf7c801bdcefdf205ef738054800b9be000a05cda9bf7c8000daefdf2002f73bf7caf7bdce
noncomputable def c865trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xeb9b791c003ee6de47002bb9b63fbf7caf7bdeefdf3bdef7b8003cdb1e37fdf205ef7bbf7c800bdeefdf2006f7babfbef7b9e6afee0dee79abfbaf7b9e6fdf200037bbf7c837bdee
noncomputable def c865tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3022450571750) c865trl c865trr
noncomputable def c865t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 48683158) c865tl c865tr
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x37bdaf7b06f605ec00def735ee60dcc0b9cdb1dcdab9b40058000), (unpackWindows 6 3 5 0x15fd7f7002a02a40028000), c865t⟩
theorem c865tll_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tll.values = true := by
  decide +kernel
theorem c865tlr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tlr.values = true := by
  decide +kernel
theorem c865tl_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3022452636853) c865tll c865tlr (by decide +kernel) c865tll_closed c865tlr_closed
theorem c865trl_closed : every (GhostNGram.checkLocal c865M c865S 2) c865trl.values = true := by
  decide +kernel
theorem c865trr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865trr.values = true := by
  decide +kernel
theorem c865tr_closed : every (GhostNGram.checkLocal c865M c865S 2) c865tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3022450571750) c865trl c865trr (by decide +kernel) c865trl_closed c865trr_closed
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 2) c865t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 48683158) c865tl c865tr (by decide +kernel) c865tl_closed c865tr_closed
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 14139948657
noncomputable def c866tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5480037953f6e05cf2d4054800028101fab9b6ff007eee6dbfc0000000ca0407e8373bb401fabdceed0002800048c00000000600a92800018001fa05ceed007eef73bb4
noncomputable def c866tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2e6d896000136fea7800037f53823f6fbdef3340004db13822a5e0001638fdb817bccd3f6e0def334fdb800bccd3f6ebdcf2d4fdbef73cb53f6e006f334fdbaf7bccd
noncomputable def c866tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1089717353653) c866tll c866tlr
noncomputable def c866trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xfdb801b9e63f6e05ee79807eaf736deedf3bdef73807e83736de01fbbdcdb7bb7c817bdceedf20def73bb7c800bdceedf200036b8054800b9beedf2006f73bb7caf7bdce
noncomputable def c866trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3ee6dec7000f36ffb5c003ee6dff6edf2bdef7bbb7cef7bdee000eb9b7b1fb7c801bdeeedf205ef7bbb7c8000dee3f6ebdee798fdbef7b9e6edf2002f7bbb7c837bdee
noncomputable def c866tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1089717385702) c866trl c866trr
noncomputable def c866t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672609958) c866tl c866tr
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x26dfef7b5ef60dec0bd801bdee6bdcc1b98173dcdab9b40058000), (unpackWindows 6 3 5 0x7e9fb70152001c0028000), c866t⟩
theorem c866tll_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tll.values = true := by
  decide +kernel
theorem c866tlr_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tlr.values = true := by
  decide +kernel
theorem c866tl_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1089717353653) c866tll c866tlr (by decide +kernel) c866tll_closed c866tlr_closed
theorem c866trl_closed : every (GhostNGram.checkLocal c866M c866S 2) c866trl.values = true := by
  decide +kernel
theorem c866trr_closed : every (GhostNGram.checkLocal c866M c866S 2) c866trr.values = true := by
  decide +kernel
theorem c866tr_closed : every (GhostNGram.checkLocal c866M c866S 2) c866tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1089717385702) c866trl c866trr (by decide +kernel) c866trl_closed c866trr_closed
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 2) c866t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672609958) c866tl c866tr (by decide +kernel) c866tl_closed c866tr_closed
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 15419948657
noncomputable def c867tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f8f3fd3fff40ff23c0c400f1000c3f0300c0f0f0fd
noncomputable def c867tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcfffeffff833fffcff80ffefc3f833fe3cff83ffe
noncomputable def c867t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61694) c867tl c867tr
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c867t⟩
theorem c867tl_closed : every (GhostNGram.checkLocal c867M c867S 2) c867tl.values = true := by
  decide +kernel
theorem c867tr_closed : every (GhostNGram.checkLocal c867M c867S 2) c867tr.values = true := by
  decide +kernel
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 2) c867t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61694) c867tl c867tr (by decide +kernel) c867tl_closed c867tr_closed
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 16699948657
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3fffffe33fc3fe33fbcfe3ff83f233f7cfdf0c4030f0c0c3c03c7c3e
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 20539948657
noncomputable def c869tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffd03c4cfdf3f43fc00c3c3030f3c31
noncomputable def c869tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fffffe33fc3fef0f8cfef3f8ffe
noncomputable def c869t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c869tl c869tr
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c869t⟩
theorem c869tl_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tl.values = true := by
  decide +kernel
theorem c869tr_closed : every (GhostNGram.checkLocal c869M c869S 1) c869tr.values = true := by
  decide +kernel
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c869tl c869tr (by decide +kernel) c869tl_closed c869tr_closed
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 124748657
noncomputable def c870tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fd0fff400f10c3f4f0fd00ff00ffc000c3f0300c0f0f031
noncomputable def c870tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffe03f0cf3fe03ff83ffe3c3f803fe3c0fbf03e0c3f833fe
noncomputable def c870t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c870tl c870tr
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c870t⟩
theorem c870tl_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tl.values = true := by
  decide +kernel
theorem c870tr_closed : every (GhostNGram.checkLocal c870M c870S 2) c870tr.values = true := by
  decide +kernel
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 2) c870t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c870tl c870tr (by decide +kernel) c870tl_closed c870tr_closed
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 188748657
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd03f4cfdf3f7c3100c3c3030f00f1
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ff8ffefff8cfe30fbc3e03fbcfe
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 252748657
noncomputable def c872t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0cffefffbcfe03f8cfe0ff83f233f7cfdf0c4030f0c0c3c03c7c3e
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c872t⟩
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  decide +kernel
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 444748657
noncomputable def c873tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1560000a04abecdf3b9c2afb57cee70002800058c00000000600ab28000180000133a0600002cce858c
noncomputable def c873tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x157cce097dbeeafccd000137cce097dbbe6fccd0000740ca0405580038950156f99fa857dbb6afccd
noncomputable def c873tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c873tll c873tlr
noncomputable def c873trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xedf33dd76fbb7cd5f3dbeedf206d76f800281b57ae0000f9be65800036af996000b57cdebbb7ccdf3dbe
noncomputable def c873trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf99d00d7dbeebbae60157babe7d97dbbe7bae601560036b18abecf757de2afb5dd5f797dbb6bbae6
noncomputable def c873tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 4087961050558) c873trl c873trr
noncomputable def c873t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 736721110670) c873tl c873tr
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0x1baedb5dbe7baeeb3dd40dad5f39be7babdb57be6f001b33a1f338000), (unpackWindows 5 3 5 0x157d5f6e02ac0028000), c873t⟩
theorem c873tll_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tll.values = true := by
  decide +kernel
theorem c873tlr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tlr.values = true := by
  decide +kernel
theorem c873tl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c873tll c873tlr (by decide +kernel) c873tll_closed c873tlr_closed
theorem c873trl_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trl.values = true := by
  decide +kernel
theorem c873trr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873trr.values = true := by
  decide +kernel
theorem c873tr_closed : every (GhostNGram.checkLocal c873M c873S 2) c873tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 4087961050558) c873trl c873trr (by decide +kernel) c873trl_closed c873trr_closed
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 2) c873t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 736721110670) c873tl c873tr (by decide +kernel) c873tl_closed c873tr_closed
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 508748657
noncomputable def c874tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c433103c4ff000c3c3033c0c3c
noncomputable def c874tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c30ff8ffefff8cfe0ff43f2f0fbcfe
noncomputable def c874t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c874tl c874tr
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c874t⟩
theorem c874tl_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tl.values = true := by
  decide +kernel
theorem c874tr_closed : every (GhostNGram.checkLocal c874M c874S 1) c874tr.values = true := by
  decide +kernel
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c874tl c874tr (by decide +kernel) c874tl_closed c874tr_closed
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 572748657
noncomputable def c875t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc303ff80cc33c3f80ff2fc0f833fe00cc800f13c3f4303c000c3f0303c0c40f32
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c875t⟩
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 2) c875t.values = true := by
  decide +kernel
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 636748657
noncomputable def c876tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfffd3c3f4fcfd3fcc4f0313f0c400f10c0f3f3f0fffc3fc30000c3f030ffcc03c3c
noncomputable def c876tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfc30300c0f03ffff83ffe3fff80003fcff8fcfe0cffbff3efc0fbfc3e3c3f80ffe
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c876t⟩
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tl.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 2) c876tr.values = true := by
  decide +kernel
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 2) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 764748657
noncomputable def c877tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffd03fc800f13c3f4f3fd0cff03ffc000c3f0300c0f0f031
noncomputable def c877tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcc3ffe3fffbfffe3cffbf3fe3c3fbf0fe0cff80ffe
noncomputable def c877t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c877tl c877tr
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c877t⟩
theorem c877tl_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tl.values = true := by
  decide +kernel
theorem c877tr_closed : every (GhostNGram.checkLocal c877M c877S 2) c877tr.values = true := by
  decide +kernel
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 2) c877t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c877tl c877tr (by decide +kernel) c877tl_closed c877tr_closed
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 828748657
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccffefffbcfef0f8cfe0ff8ffd33f7cfdf0c4030f0c0c3c03c43f2
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 892748657
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffbffef3fbc3e33f83fef3f40f133f4c3c00c3c30f0c43f2
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 1084748657
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff4fffd003c40ff13c3f433fc0fff00ff0000c3f0300c0f0f031
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffe03fcc0ffe0fff8fffe0cff8f3fefc0f8f0fefc3fbf3fe
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 2) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 2) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 1148748657
noncomputable def c881tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fd3fff400f103fc4f0fd0cff03ffc000c3f0300c0f0f031
noncomputable def c881tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffe03fcc0ffe0fff8fffe0cff8f3fefc0f8f0fefc3fbf3fe
noncomputable def c881t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c881tl c881tr
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c881t⟩
theorem c881tl_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tl.values = true := by
  decide +kernel
theorem c881tr_closed : every (GhostNGram.checkLocal c881M c881S 2) c881tr.values = true := by
  decide +kernel
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 2) c881t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c881tl c881tr (by decide +kernel) c881tl_closed c881tr_closed
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 1212748657
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffbffef3fbc3e33f83fef3f40f133f4c3c00c3c30f0c43f2
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 1276748657
noncomputable def c883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ffbffef3fbc3e33f83fef3f40f133f4c3c00c3c30f0c43f2
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c883t⟩
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  decide +kernel
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 4284908657
noncomputable def c884tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13cf3f3cf0c7c3c00c3c3030f033c
noncomputable def c884tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf330fcc3333f03ef3c4cfdf3f7c3e
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c884t⟩
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  decide +kernel
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 4924908657
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fcf3333fc3ef3f703e33cc0f1fff3c310ff0030f0c0c3c3ff0cfd
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 4988908657
noncomputable def c886tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fd3cff400f103fc4f0fd0cff03ffc000c3f0300c0f0f031
noncomputable def c886tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff8f0fefc3f803fefc0f8c0fe0fff4fffdf00fbc0fe
noncomputable def c886tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c886tll c886tlr
noncomputable def c886trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3cc3ffe3fffbfffe03ff8cffe0cff8f3fefcffbcffe
noncomputable def c886trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff3cf3cf03f3c3fcf3ffccf0cf3cfcc0ff30ffcc33cf
noncomputable def c886tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13299) c886trl c886trr
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246782) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c886t⟩
theorem c886tll_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tll.values = true := by
  decide +kernel
theorem c886tlr_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tlr.values = true := by
  decide +kernel
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c886tll c886tlr (by decide +kernel) c886tll_closed c886tlr_closed
theorem c886trl_closed : every (GhostNGram.checkLocal c886M c886S 2) c886trl.values = true := by
  decide +kernel
theorem c886trr_closed : every (GhostNGram.checkLocal c886M c886S 2) c886trr.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13299) c886trl c886trr (by decide +kernel) c886trl_closed c886trr_closed
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 2) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246782) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 7740908657
noncomputable def c887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33fc3e333ccfd33c7cf1f3f7c313cf3f3cf0f0030f0c0c3c0cf00f1
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c887t⟩
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  decide +kernel
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 9021548657
noncomputable def c888tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf40f10cf4c3100c3c3030f3c31
noncomputable def c888tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33f00f333fcc233f7cfd330bc3e
noncomputable def c888t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c888tl c888tr
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c888t⟩
theorem c888tl_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tl.values = true := by
  decide +kernel
theorem c888tr_closed : every (GhostNGram.checkLocal c888M c888S 1) c888tr.values = true := by
  decide +kernel
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c888tl c888tr (by decide +kernel) c888tl_closed c888tr_closed
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 9022188657
noncomputable def c889tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333d3c3f40f313c0c40331003c433f00ffc030f0000c3f0300f3c0303c
noncomputable def c889tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cf03f3cf0cf0cff83ffe0333c333e0c3f8fcc203ff4f0c2fc0f83cfe
noncomputable def c889t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c889tl c889tr
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0xf0c0), c889t⟩
theorem c889tl_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tl.values = true := by
  decide +kernel
theorem c889tr_closed : every (GhostNGram.checkLocal c889M c889S 2) c889tr.values = true := by
  decide +kernel
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 2) c889t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c889tl c889tr (by decide +kernel) c889tl_closed c889tr_closed
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 9023788657
noncomputable def c890tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4f03103cc43ff0000c3f0300cfc0303c
noncomputable def c890tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c3ffe3c33ff03e3c3f40ffd3c3c833fe
noncomputable def c890t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13117) c890tl c890tr
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c890t⟩
theorem c890tl_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tl.values = true := by
  decide +kernel
theorem c890tr_closed : every (GhostNGram.checkLocal c890M c890S 2) c890tr.values = true := by
  decide +kernel
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 2) c890t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13117) c890tl c890tr (by decide +kernel) c890tl_closed c890tr_closed
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part150
