import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part145
noncomputable def c2696M : Machine 4 := unpackMachine4 20930076477
noncomputable def c2696tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35e8281000a37c5aa0aa380002810000000ca04002c5af9a0000000006014728000180000a0001430002be6f9a0
noncomputable def c2696tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15401be27c00045af4030000f9bd00c0004df37952a8e000de540003e2d7950000d7cde540550000382
noncomputable def c2696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81691265) c2696tl c2696tr
noncomputable def c2696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x4df36be637c5f37c5af00def8b40018000), (unpackWindows 4 3 5 0x154551c0028000), c2696t⟩
theorem c2696tl_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tl.values = true := by
  decide +kernel
theorem c2696tr_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696tr.values = true := by
  decide +kernel
theorem c2696t_closed : every (GhostNGram.checkLocal c2696M c2696S 2) c2696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81691265) c2696tl c2696tr (by decide +kernel) c2696tl_closed c2696tr_closed
noncomputable def c2696 : VerifiedNonhalting4 := ⟨c2696M,
  GhostNGram.check_neverHalts c2696M c2696S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2696t_closed)⟩
noncomputable def c2697M : Machine 4 := unpackMachine4 21058076477
noncomputable def c2697t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x116bd00c055006f89f0000f42100c05500003820000842100c00035e84032a8e000de54aa380002810000000ca04002800050c000000006014728000180000a37c5aa00003e2d795
noncomputable def c2697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xdf18b5e01bdf16b5e87a1084200018000), (unpackWindows 4 3 5 0x154551c0028000), c2697t⟩
theorem c2697t_closed : every (GhostNGram.checkLocal c2697M c2697S 2) c2697t.values = true := by
  decide +kernel
noncomputable def c2697 : VerifiedNonhalting4 := ⟨c2697M,
  GhostNGram.check_neverHalts c2697M c2697S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2697t_closed)⟩
noncomputable def c2698M : Machine 4 := unpackMachine4 21698076477
noncomputable def c2698t : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x116bd20c055006f89f0000f4a520c0550000382000094a520c00035e94832a8e000de54aa380002810000000ca04002800050c000000006014728000180000a37c5aa00003e2d795
noncomputable def c2698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0xdf18b5e01bdf16b5e97a5294a40018000), (unpackWindows 4 3 5 0x154551c0028000), c2698t⟩
theorem c2698t_closed : every (GhostNGram.checkLocal c2698M c2698S 2) c2698t.values = true := by
  decide +kernel
noncomputable def c2698 : VerifiedNonhalting4 := ⟨c2698M,
  GhostNGram.check_neverHalts c2698M c2698S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2698t_closed)⟩
noncomputable def c2699M : Machine 4 := unpackMachine4 21765276477
noncomputable def c2699tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcff103fc70ff1003c43031cc0c700f13cf3033ccccf33000c000c0f0300c033f3cc
noncomputable def c2699tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fffc3ff00ffcc0cef033b03ff000c830fdcc3f4fff10ffc73ff1fffc4c032
noncomputable def c2699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249841) c2699tl c2699tr
noncomputable def c2699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2699t⟩
theorem c2699tl_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tl.values = true := by
  decide +kernel
theorem c2699tr_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699tr.values = true := by
  decide +kernel
theorem c2699t_closed : every (GhostNGram.checkLocal c2699M c2699S 2) c2699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249841) c2699tl c2699tr (by decide +kernel) c2699tl_closed c2699tr_closed
noncomputable def c2699 : VerifiedNonhalting4 := ⟨c2699M,
  GhostNGram.check_neverHalts c2699M c2699S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2699t_closed)⟩
noncomputable def c2700M : Machine 4 := unpackMachine4 21771676477
noncomputable def c2700tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cff1c3fc4cff1c03c73031003c40ff1fcf3333cc3cf30300c000c0f0300cf303031
noncomputable def c2700tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fffc3ff00ffcc0cef033b03ff300cb30fd000cbfff1cffc4fff10c3f7000e
noncomputable def c2700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2700tl c2700tr
noncomputable def c2700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2700t⟩
theorem c2700tl_closed : every (GhostNGram.checkLocal c2700M c2700S 2) c2700tl.values = true := by
  decide +kernel
theorem c2700tr_closed : every (GhostNGram.checkLocal c2700M c2700S 2) c2700tr.values = true := by
  decide +kernel
theorem c2700t_closed : every (GhostNGram.checkLocal c2700M c2700S 2) c2700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2700tl c2700tr (by decide +kernel) c2700tl_closed c2700tr_closed
noncomputable def c2700 : VerifiedNonhalting4 := ⟨c2700M,
  GhostNGram.check_neverHalts c2700M c2700S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2700t_closed)⟩
noncomputable def c2701M : Machine 4 := unpackMachine4 21774876477
noncomputable def c2701tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf03c40ff1cc0c400f1303c433cc3cf30300c000c0f030cc033f3cc
noncomputable def c2701tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30fffc3fff033b003f00fff30fd300cbfff1cffc4fff10c3f4c0ce
noncomputable def c2701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2701tl c2701tr
noncomputable def c2701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2701t⟩
theorem c2701tl_closed : every (GhostNGram.checkLocal c2701M c2701S 2) c2701tl.values = true := by
  decide +kernel
theorem c2701tr_closed : every (GhostNGram.checkLocal c2701M c2701S 2) c2701tr.values = true := by
  decide +kernel
theorem c2701t_closed : every (GhostNGram.checkLocal c2701M c2701S 2) c2701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2701tl c2701tr (by decide +kernel) c2701tl_closed c2701tr_closed
noncomputable def c2701 : VerifiedNonhalting4 := ⟨c2701M,
  GhostNGram.check_neverHalts c2701M c2701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2701t_closed)⟩
noncomputable def c2702M : Machine 4 := unpackMachine4 21787676477
noncomputable def c2702tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffc73ff1fc3c400f13c3c40ff1fcf3033cc3cf30300c000c0f030fc0333031
noncomputable def c2702tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fffc3fff033bf3323033803ffccccbc0320cccb30fdfffc430fd300c8f332
noncomputable def c2702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65521) c2702tl c2702tr
noncomputable def c2702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2702t⟩
theorem c2702tl_closed : every (GhostNGram.checkLocal c2702M c2702S 2) c2702tl.values = true := by
  decide +kernel
theorem c2702tr_closed : every (GhostNGram.checkLocal c2702M c2702S 2) c2702tr.values = true := by
  decide +kernel
theorem c2702t_closed : every (GhostNGram.checkLocal c2702M c2702S 2) c2702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65521) c2702tl c2702tr (by decide +kernel) c2702tl_closed c2702tr_closed
noncomputable def c2702 : VerifiedNonhalting4 := ⟨c2702M,
  GhostNGram.check_neverHalts c2702M c2702S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2702t_closed)⟩
noncomputable def c2703M : Machine 4 := unpackMachine4 21797276477
noncomputable def c2703tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff10ffc7f3cccc0c400f1cc03033cc000c0f0300c030f3cc
noncomputable def c2703tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fffc0fe00ffcc3ffcc3f4c0323ffc7fff10c3f4c0fe
noncomputable def c2703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212977) c2703tl c2703tr
noncomputable def c2703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2703t⟩
theorem c2703tl_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tl.values = true := by
  decide +kernel
theorem c2703tr_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703tr.values = true := by
  decide +kernel
theorem c2703t_closed : every (GhostNGram.checkLocal c2703M c2703S 2) c2703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212977) c2703tl c2703tr (by decide +kernel) c2703tl_closed c2703tr_closed
noncomputable def c2703 : VerifiedNonhalting4 := ⟨c2703M,
  GhostNGram.check_neverHalts c2703M c2703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2703t_closed)⟩
noncomputable def c2704M : Machine 4 := unpackMachine4 21800476477
noncomputable def c2704tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff13cfc7f3f10cfc73031003c733f13cf33f0cc0cf30300c000c0f0303c333f3cc
noncomputable def c2704tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3ff00ffcc3ff303fcc0fef03fbc0ff300c830fdcc3f7fff1cffc4fff1cc0f7c03e
noncomputable def c2704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2704tl c2704tr
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2704t⟩
theorem c2704tl_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704tl.values = true := by
  decide +kernel
theorem c2704tr_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704tr.values = true := by
  decide +kernel
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2704tl c2704tr (by decide +kernel) c2704tl_closed c2704tr_closed
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 21803676477
noncomputable def c2705tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28df36a12a0e000de562b380037958ace0000a05ad6d6f5c5c2a0e0000a0400000032816b5af9d7170056806fc4c2b5af9d71716728000180000000006010728000180000a0001030ad6d6f5c5c
noncomputable def c2705tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc4560000e0b71580003828ee37adebb63b8ceb7aed6e237adebb405400003826b5b7addb84056deb76e12b5b7addb84ad6ceb76e18ee237ceab4056ceb76e16b5b3addb85b88ceb7aed
noncomputable def c2705tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1892081941165) c2705tll c2705tlr
noncomputable def c2705trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x371ddeb78d66b717ade35b11ddeb78d6c4773ade35b71d8df38d66b713ade35b71dceb78d66b7037ce359b88806fdce8ee201bf73b11d80038be8ee20001638adc00038bedc76000e2fb11d8df38d6
noncomputable def c2705trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xc4775bd6f1f71dd6f5bc72b715bd6f1f11dbe75bc7dc76f9d6f1dadc56f5bc72b70f9d6f1f115806f99fdc5601be67e3b8d6f5dde8ee2f9d7779b88d6f5dde015001be67dadc3e75bc7
noncomputable def c2705tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1892132806110) c2705trl c2705trr
noncomputable def c2705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1892067313038) c2705tl c2705tr
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xbd6f3adeb7abe751be601bc0018000), (unpackWindows 16 3 5 0xdc7788edadc15b88ee2dc45ad695ad015bb8af11580a88ace541c0028000), c2705t⟩
theorem c2705tll_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tll.values = true := by
  decide +kernel
theorem c2705tlr_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tlr.values = true := by
  decide +kernel
theorem c2705tl_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1892081941165) c2705tll c2705tlr (by decide +kernel) c2705tll_closed c2705tlr_closed
theorem c2705trl_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705trl.values = true := by
  decide +kernel
theorem c2705trr_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705trr.values = true := by
  decide +kernel
theorem c2705tr_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1892132806110) c2705trl c2705trr (by decide +kernel) c2705trl_closed c2705trr_closed
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1892067313038) c2705tl c2705tr (by decide +kernel) c2705tl_closed c2705tr_closed
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 21816476477
noncomputable def c2706tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc433f1ccfc4f0f1cc0c400f1fc3c4f3ccfc33033ccfc03000303c0c0300c3c333f3cc
noncomputable def c2706tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c3ff00ffcc3ff303fbc032f00fbc0fecc3f7fff10c3f73ff103fc43ff13ffc4c032
noncomputable def c2706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259057) c2706tl c2706tr
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c2706t⟩
theorem c2706tl_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706tl.values = true := by
  decide +kernel
theorem c2706tr_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706tr.values = true := by
  decide +kernel
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259057) c2706tl c2706tr (by decide +kernel) c2706tl_closed c2706tr_closed
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 23045276477
noncomputable def c2707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f4ffd03c70f133f40cc0f3000c00c3c303030c31
noncomputable def c2707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcffcfff0f3b3ce0ffcff200383f200cb032cfc80ce
noncomputable def c2707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2707tl c2707tr
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2707t⟩
theorem c2707tl_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tl.values = true := by
  decide +kernel
theorem c2707tr_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707tr.values = true := by
  decide +kernel
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 1) c2707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2707tl c2707tr (by decide +kernel) c2707tl_closed c2707tr_closed
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 23051676477
noncomputable def c2708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffd00c8cfdf3f4ffd30c40f100c3c3030330f1
noncomputable def c2708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fff3ce0fff3ff00380ce0fcb3f23fc83ce
noncomputable def c2708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2708tl c2708tr
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2708t⟩
theorem c2708tl_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tl.values = true := by
  decide +kernel
theorem c2708tr_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708tr.values = true := by
  decide +kernel
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2708tl c2708tr (by decide +kernel) c2708tl_closed c2708tr_closed
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 23054876477
noncomputable def c2709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff4cfdf3f4ffd30c40f100c3c3030330f1
noncomputable def c2709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff03fc3ffcffc3ce0fcb3f23fcb3ce
noncomputable def c2709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2709tl c2709tr
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2709t⟩
theorem c2709tl_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tl.values = true := by
  decide +kernel
theorem c2709tr_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709tr.values = true := by
  decide +kernel
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 1) c2709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2709tl c2709tr (by decide +kernel) c2709tl_closed c2709tr_closed
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 23061276477
noncomputable def c2710tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x55b6b5ac52a26dad6b14055806dac50001170ca04a8380036952a2636d6b14002d62e40c2a0e0000a04000562e180000000006010728000180000a00010300000003281
noncomputable def c2710tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x5436b58cf01515ad633c0028db58af01515ac66e8054006d89f000b5ad62bc0028db15a2000b5ac568800036b17162a275ad6b14054000038200015ac5c5805436b19ba
noncomputable def c2710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 23042153157) c2710tl c2710tr
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x56b56d6a36d6b58b6b1ac5c01b40018000), (unpackWindows 4 3 5 0x150541c0028000), c2710t⟩
theorem c2710tl_closed : every (GhostNGram.checkLocal c2710M c2710S 2) c2710tl.values = true := by
  decide +kernel
theorem c2710tr_closed : every (GhostNGram.checkLocal c2710M c2710S 2) c2710tr.values = true := by
  decide +kernel
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 2) c2710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 23042153157) c2710tl c2710tr (by decide +kernel) c2710tl_closed c2710tr_closed
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 23067676477
noncomputable def c2711tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c4f31ff33f0cf330c31f033ff03033f3000c3c30f3c0f0c
noncomputable def c2711tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcb0323ff4cfdf3f7ffd30f4ff1ffc4cf103c70f1f3c4f3d
noncomputable def c2711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2711tll c2711tlr
noncomputable def c2711trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303bc0e0038ff2ffcb00e0fcbf32c3cb332f0c83323ccb3f2
noncomputable def c2711trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffc0ffc3ff3ff3f383cecf3bf0ecc38f0ec33bfce
noncomputable def c2711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2711trl c2711trr
noncomputable def c2711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2711tl c2711tr
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2711t⟩
theorem c2711tll_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tll.values = true := by
  decide +kernel
theorem c2711tlr_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tlr.values = true := by
  decide +kernel
theorem c2711tl_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2711tll c2711tlr (by decide +kernel) c2711tll_closed c2711tlr_closed
theorem c2711trl_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711trl.values = true := by
  decide +kernel
theorem c2711trr_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711trr.values = true := by
  decide +kernel
theorem c2711tr_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2711trl c2711trr (by decide +kernel) c2711trl_closed c2711trr_closed
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 1) c2711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2711tl c2711tr (by decide +kernel) c2711tl_closed c2711tr_closed
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 23080476477
noncomputable def c2712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3c4cfdf3f4c3100c3c3030300f1
noncomputable def c2712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffcff83ffcffcff2c0c83f2cfc83fe
noncomputable def c2712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2712tl c2712tr
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2712t⟩
theorem c2712tl_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tl.values = true := by
  decide +kernel
theorem c2712tr_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712tr.values = true := by
  decide +kernel
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 1) c2712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2712tl c2712tr (by decide +kernel) c2712tl_closed c2712tr_closed
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 23083676477
noncomputable def c2713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0c83f2fff7cfd3ff7032c3c7c3103c4c0c00c3c3030c4cfd
noncomputable def c2713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff3ffbffecfffcfe0ffbc3e3fcbff233fb3fe
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2713t⟩
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tl.values = true := by
  decide +kernel
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713tr.values = true := by
  decide +kernel
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 1) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 23086876477
noncomputable def c2714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff4cfdf3f4ffd30c40f100c3c3030330f1
noncomputable def c2714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcffc3fe0fcb3f23fcb3fe
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2714t⟩
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tl.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tr.values = true := by
  decide +kernel
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 23099676477
noncomputable def c2715tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffdc3c4cfdf3f4c3100c3c3030300f1
noncomputable def c2715tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfffcff83ffcffcff2c0c83f2cfc83fe
noncomputable def c2715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2715tl c2715tr
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2715t⟩
theorem c2715tl_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tl.values = true := by
  decide +kernel
theorem c2715tr_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715tr.values = true := by
  decide +kernel
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2715tl c2715tr (by decide +kernel) c2715tl_closed c2715tr_closed
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 24706076477
noncomputable def c2716tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcc03f30cfcc0ff30c3cc0cf30000c0f03003cc3cf30
noncomputable def c2716tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4ff0cffc333031f3c303f0c03c330f0c33c333f0c
noncomputable def c2716tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12300) c2716tlll c2716tllr
noncomputable def c2716tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f4fcf1ff3c430fdf33c43cf1033c70cf1333c73cf1
noncomputable def c2716tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333fd3f3f7fcfd0cff43cfdc33f4ccfdf33f73cfd
noncomputable def c2716tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3325) c2716tlrl c2716tlrr
noncomputable def c2716tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2716tll c2716tlr
noncomputable def c2716trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc80ff2c3fc8cff2c0fc8c3f2cfff4c03200fcbc3f2
noncomputable def c2716trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33f0ff3c303f0f0fc30cf0f33c3c0f0cc3c3f0f0cf3c3
noncomputable def c2716trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 963) c2716trll c2716trlr
noncomputable def c2716trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xccffcc3fff0ffc33fffff0c03ff0ff0f3fc33ff0f03ff
noncomputable def c2716trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffff0ffff3fff3fffccffffcffc0fffc3fffcfff
noncomputable def c2716trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62463) c2716trrl c2716trrr
noncomputable def c2716tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249795) c2716trl c2716trr
noncomputable def c2716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16381) c2716tl c2716tr
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2716t⟩
theorem c2716tlll_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tlll.values = true := by
  decide +kernel
theorem c2716tllr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tllr.values = true := by
  decide +kernel
theorem c2716tll_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12300) c2716tlll c2716tllr (by decide +kernel) c2716tlll_closed c2716tllr_closed
theorem c2716tlrl_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tlrl.values = true := by
  decide +kernel
theorem c2716tlrr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tlrr.values = true := by
  decide +kernel
theorem c2716tlr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3325) c2716tlrl c2716tlrr (by decide +kernel) c2716tlrl_closed c2716tlrr_closed
theorem c2716tl_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2716tll c2716tlr (by decide +kernel) c2716tll_closed c2716tlr_closed
theorem c2716trll_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716trll.values = true := by
  decide +kernel
theorem c2716trlr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716trlr.values = true := by
  decide +kernel
theorem c2716trl_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 963) c2716trll c2716trlr (by decide +kernel) c2716trll_closed c2716trlr_closed
theorem c2716trrl_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716trrl.values = true := by
  decide +kernel
theorem c2716trrr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716trrr.values = true := by
  decide +kernel
theorem c2716trr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62463) c2716trrl c2716trrr (by decide +kernel) c2716trrl_closed c2716trrr_closed
theorem c2716tr_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249795) c2716trl c2716trr (by decide +kernel) c2716trl_closed c2716trr_closed
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 2) c2716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16381) c2716tl c2716tr (by decide +kernel) c2716tl_closed c2716tr_closed
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 181468477
noncomputable def c2717tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff0f3c03f0cfc30f000c0c3003c0cf0
noncomputable def c2717tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c703103c4fcc3030cccf333fcc
noncomputable def c2717tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16368) c2717tll c2717tlr
noncomputable def c2717trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f343cdcf340cdcfc4ff1ffc70cd
noncomputable def c2717trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x300c3fecff80fec0c803ec0fb0fe
noncomputable def c2717tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16333) c2717trl c2717trr
noncomputable def c2717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2717tl c2717tr
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2717t⟩
theorem c2717tll_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tll.values = true := by
  decide +kernel
theorem c2717tlr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tlr.values = true := by
  decide +kernel
theorem c2717tl_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16368) c2717tll c2717tlr (by decide +kernel) c2717tll_closed c2717tlr_closed
theorem c2717trl_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717trl.values = true := by
  decide +kernel
theorem c2717trr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717trr.values = true := by
  decide +kernel
theorem c2717tr_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16333) c2717trl c2717trr (by decide +kernel) c2717trl_closed c2717trr_closed
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2717tl c2717tr (by decide +kernel) c2717tl_closed c2717tr_closed
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 2690292477
noncomputable def c2718tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc031003c7300c0cc33330c0ccc33330000c3303000cc0300c
noncomputable def c2718tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300fccc3cc0f2333cb300303334cccd033c4ccf130334c032
noncomputable def c2718t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2718tl c2718tr
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2718t⟩
theorem c2718tl_closed : every (GhostNGram.checkLocal c2718M c2718S 2) c2718tl.values = true := by
  decide +kernel
theorem c2718tr_closed : every (GhostNGram.checkLocal c2718M c2718S 2) c2718tr.values = true := by
  decide +kernel
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 2) c2718t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2718tl c2718tr (by decide +kernel) c2718tl_closed c2718tr_closed
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 3970292477
noncomputable def c2719tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf10c030330c300c43330000c3303000cc33330
noncomputable def c2719tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3330f333cb3003cc03cc032303340ccd33334c0f2
noncomputable def c2719t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2719tl c2719tr
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c2719t⟩
theorem c2719tl_closed : every (GhostNGram.checkLocal c2719M c2719S 2) c2719tl.values = true := by
  decide +kernel
theorem c2719tr_closed : every (GhostNGram.checkLocal c2719M c2719S 2) c2719tr.values = true := by
  decide +kernel
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 2) c2719t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2719tl c2719tr (by decide +kernel) c2719tl_closed c2719tr_closed
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 5250292477
noncomputable def c2720tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x155fb3ba8a8000ba8c9430aa38072ea0000aceea2a00006a3218000000000600e828000180ad8a0000600002800050c
noncomputable def c2720tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x318c6a32c542ab1a8cb153eac6a32c545631a8cb1500556a32c54000b2eea2a155fcbba8a8c57f2eea2a2bf56a32c54
noncomputable def c2720tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3392944187560) c2720tlll c2720tllr
noncomputable def c2720tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x315f818c5742aaa01cbb63eaa8072ed8557e06315d15570e4ced8faaa0033b61557018ced8c55c0633b631570e4ced8
noncomputable def c2720tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x7751915556c00018354740003915556c000e4540000003281c57e39315d14740000281556c0000a040004643281
noncomputable def c2720tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1468759590260) c2720tlrl c2720tlrr
noncomputable def c2720tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 732963065560) c2720tll c2720tlr
noncomputable def c2720trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55019dd55faab2677ee558ac99dfb9c62b2677ee718ab19dfb92aaac677ee7eaab19dfb9562ac677ee4aaac99dfb9
noncomputable def c2720trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000382faabdd465f558af75197dc62bdd465f6aeb007267501543977556bf50e5dd55abac00319d4aaaf75197d
noncomputable def c2720trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3020705881429) c2720trll c2720trlr
noncomputable def c2720trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xaaab3ba747c631dd46b28aa38000403faaa0002ccfeac7751acaafd401caac80557751aca2ab1dd46b2958c7751aca
noncomputable def c2720trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x31570e5db6b555c0676daf157019db6b555c3976daf18acbba747c62acee9d1caaacbba747562b2ee9d1feaa8003b4b
noncomputable def c2720trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1480341563207) c2720trrl c2720trrr
noncomputable def c2720tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3020704238258) c2720trl c2720trr
noncomputable def c2720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22832078109) c2720tl c2720tr
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x1cba06765dd33bad46401cbba88e4c031800300018000), (unpackWindows 19 3 5 0x18afd55fe3185631f560aac2ab6c62aac57eaa9555c55caababf500aa51d0551c0028000), c2720t⟩
theorem c2720tlll_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720tlll.values = true := by
  decide +kernel
theorem c2720tllr_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720tllr.values = true := by
  decide +kernel
theorem c2720tll_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3392944187560) c2720tlll c2720tllr (by decide +kernel) c2720tlll_closed c2720tllr_closed
theorem c2720tlrl_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720tlrl.values = true := by
  decide +kernel
theorem c2720tlrr_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720tlrr.values = true := by
  decide +kernel
theorem c2720tlr_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1468759590260) c2720tlrl c2720tlrr (by decide +kernel) c2720tlrl_closed c2720tlrr_closed
theorem c2720tl_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 732963065560) c2720tll c2720tlr (by decide +kernel) c2720tll_closed c2720tlr_closed
theorem c2720trll_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720trll.values = true := by
  decide +kernel
theorem c2720trlr_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720trlr.values = true := by
  decide +kernel
theorem c2720trl_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3020705881429) c2720trll c2720trlr (by decide +kernel) c2720trll_closed c2720trlr_closed
theorem c2720trrl_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720trrl.values = true := by
  decide +kernel
theorem c2720trrr_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720trrr.values = true := by
  decide +kernel
theorem c2720trr_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1480341563207) c2720trrl c2720trrr (by decide +kernel) c2720trrl_closed c2720trrr_closed
theorem c2720tr_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3020704238258) c2720trl c2720trr (by decide +kernel) c2720trl_closed c2720trr_closed
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 2) c2720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22832078109) c2720tl c2720tr (by decide +kernel) c2720tl_closed c2720tr_closed
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part145
