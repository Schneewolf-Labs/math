import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part137
noncomputable def c2704M : Machine 4 := unpackMachine4 1134931357
noncomputable def c2704tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3c83cf23cf34ffcd00cc80c0d3c3343f0c000c0330c00304fccd
noncomputable def c2704tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fffcfff33fc3cffcf3fc0cffc333f0f8f33e3fcfbf333
noncomputable def c2704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61502) c2704tl c2704tr
noncomputable def c2704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2704t⟩
theorem c2704tl_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704tl.values = true := by
  decide +kernel
theorem c2704tr_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704tr.values = true := by
  decide +kernel
theorem c2704t_closed : every (GhostNGram.checkLocal c2704M c2704S 2) c2704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61502) c2704tl c2704tr (by decide +kernel) c2704tl_closed c2704tr_closed
noncomputable def c2704 : VerifiedNonhalting4 := ⟨c2704M,
  GhostNGram.check_neverHalts c2704M c2704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2704t_closed)⟩
noncomputable def c2705M : Machine 4 := unpackMachine4 1134931377
noncomputable def c2705tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc830f203334f3cd3ff3400c103304330c000c003300fc30f0cd
noncomputable def c2705tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f3fffcc3f33fc3cffcf33fcfbf0333c0f80c3e3ccf83333
noncomputable def c2705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15602) c2705tl c2705tr
noncomputable def c2705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2705t⟩
theorem c2705tl_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tl.values = true := by
  decide +kernel
theorem c2705tr_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705tr.values = true := by
  decide +kernel
theorem c2705t_closed : every (GhostNGram.checkLocal c2705M c2705S 2) c2705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15602) c2705tl c2705tr (by decide +kernel) c2705tl_closed c2705tr_closed
noncomputable def c2705 : VerifiedNonhalting4 := ⟨c2705M,
  GhostNGram.check_neverHalts c2705M c2705S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2705t_closed)⟩
noncomputable def c2706M : Machine 4 := unpackMachine4 1134931437
noncomputable def c2706tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc1033040f3c3ffc0333c0fcf033f03cfc0f0f0000c00f303f3c03ff0
noncomputable def c2706tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfcffff33c0f8ff3efc0cc03320c3c83fcd0cf340fcd3ff343cf2
noncomputable def c2706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61645) c2706tl c2706tr
noncomputable def c2706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2706t⟩
theorem c2706tl_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706tl.values = true := by
  decide +kernel
theorem c2706tr_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706tr.values = true := by
  decide +kernel
theorem c2706t_closed : every (GhostNGram.checkLocal c2706M c2706S 2) c2706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61645) c2706tl c2706tr (by decide +kernel) c2706tl_closed c2706tr_closed
noncomputable def c2706 : VerifiedNonhalting4 := ⟨c2706M,
  GhostNGram.check_neverHalts c2706M c2706S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2706t_closed)⟩
noncomputable def c2707M : Machine 4 := unpackMachine4 1134931457
noncomputable def c2707tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x330400c13c3040f3c000c00f300ccf03f3c
noncomputable def c2707tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3433cd03f34ffc10cf04f3c10ff04f0cd
noncomputable def c2707tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64705) c2707tll c2707tlr
noncomputable def c2707trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcf80f3e0fcf8f03e00cc830f20f3c8333e
noncomputable def c2707trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffcc3ff33ffccf3f33c3ccfcf30cfcff3f3
noncomputable def c2707tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c2707trl c2707trr
noncomputable def c2707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c2707tl c2707tr
noncomputable def c2707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2707t⟩
theorem c2707tll_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707tll.values = true := by
  decide +kernel
theorem c2707tlr_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707tlr.values = true := by
  decide +kernel
theorem c2707tl_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64705) c2707tll c2707tlr (by decide +kernel) c2707tll_closed c2707tlr_closed
theorem c2707trl_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707trl.values = true := by
  decide +kernel
theorem c2707trr_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707trr.values = true := by
  decide +kernel
theorem c2707tr_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c2707trl c2707trr (by decide +kernel) c2707trl_closed c2707trr_closed
theorem c2707t_closed : every (GhostNGram.checkLocal c2707M c2707S 2) c2707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c2707tl c2707tr (by decide +kernel) c2707tl_closed c2707tr_closed
noncomputable def c2707 : VerifiedNonhalting4 := ⟨c2707M,
  GhostNGram.check_neverHalts c2707M c2707S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2707t_closed)⟩
noncomputable def c2708M : Machine 4 := unpackMachine4 1134931477
noncomputable def c2708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc330cc8cf2f3c80c13334f3c00c033cfcf3ccd
noncomputable def c2708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2708t⟩
theorem c2708t_closed : every (GhostNGram.checkLocal c2708M c2708S 1) c2708t.values = true := by
  decide +kernel
noncomputable def c2708 : VerifiedNonhalting4 := ⟨c2708M,
  GhostNGram.check_neverHalts c2708M c2708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2708t_closed)⟩
noncomputable def c2709M : Machine 4 := unpackMachine4 1134931497
noncomputable def c2709tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcd00cc80fcd3c33433cd0ff343f3c00304333c000c00f3003cf00cc1
noncomputable def c2709tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffcffff33cfcff3f30ffccf0f33f3ccff3e0f3c8f03efc0cc33f3
noncomputable def c2709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2709tl c2709tr
noncomputable def c2709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2709t⟩
theorem c2709tl_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709tl.values = true := by
  decide +kernel
theorem c2709tr_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709tr.values = true := by
  decide +kernel
theorem c2709t_closed : every (GhostNGram.checkLocal c2709M c2709S 2) c2709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2709tl c2709tr (by decide +kernel) c2709tl_closed c2709tr_closed
noncomputable def c2709 : VerifiedNonhalting4 := ⟨c2709M,
  GhostNGram.check_neverHalts c2709M c2709S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2709t_closed)⟩
noncomputable def c2710M : Machine 4 := unpackMachine4 1134931557
noncomputable def c2710tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff34f0cd03334f3cd0fcf000c1000c003300ccf00cc1
noncomputable def c2710tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffcff0f3ff3cff3f33ccf8ff3e0c3c83cf23c0fbf033
noncomputable def c2710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2710tl c2710tr
noncomputable def c2710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c2710t⟩
theorem c2710tl_closed : every (GhostNGram.checkLocal c2710M c2710S 2) c2710tl.values = true := by
  decide +kernel
theorem c2710tr_closed : every (GhostNGram.checkLocal c2710M c2710S 2) c2710tr.values = true := by
  decide +kernel
theorem c2710t_closed : every (GhostNGram.checkLocal c2710M c2710S 2) c2710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2710tl c2710tr (by decide +kernel) c2710tl_closed c2710tr_closed
noncomputable def c2710 : VerifiedNonhalting4 := ⟨c2710M,
  GhostNGram.check_neverHalts c2710M c2710S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2710t_closed)⟩
noncomputable def c2711M : Machine 4 := unpackMachine4 1134939217
noncomputable def c2711tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xed7c21083d6bdf08420f40038132835000f08420d4003ca1083501db08420f4000421081d00009942074000421020100000000600000000320100012840804076800992d
noncomputable def c2711tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7bde04ca0f5af780099557bde99420f4ed7813283d6bde04ca0f4076a65083d3b5e99420f5af7ca1083d01db28420f4ed7ca1083d7bdf28420f5af7a65083d
noncomputable def c2711tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128091351101) c2711tll c2711tlr
noncomputable def c2711trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x76ca107c23b5f2841f09af7c2107c201db0841f08ed7c2107c27bdf0841f08003c210692000f2841a48076800058e00000190e080004204382000e000da49ef78000aa6
noncomputable def c2711trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3b56000120defa80004837bde04c9f09af780097ca7bde0025f29ef7a6507c23b5e04c9f08ed7a6507c27bdf2841f08076a6507c26bde9941f09af781327c2
noncomputable def c2711tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1853221832642) c2711trl c2711trr
noncomputable def c2711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2128022116693) c2711tl c2711tr
noncomputable def c2711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x4c93284a10842000240018000), (unpackWindows 6 3 5 0x1ef7b5ef3b5e03b40038000), c2711t⟩
theorem c2711tll_closed : every (GhostNGram.checkLocal c2711M c2711S 2) c2711tll.values = true := by
  decide +kernel
theorem c2711tlr_closed : every (GhostNGram.checkLocal c2711M c2711S 2) c2711tlr.values = true := by
  decide +kernel
theorem c2711tl_closed : every (GhostNGram.checkLocal c2711M c2711S 2) c2711tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128091351101) c2711tll c2711tlr (by decide +kernel) c2711tll_closed c2711tlr_closed
theorem c2711trl_closed : every (GhostNGram.checkLocal c2711M c2711S 2) c2711trl.values = true := by
  decide +kernel
theorem c2711trr_closed : every (GhostNGram.checkLocal c2711M c2711S 2) c2711trr.values = true := by
  decide +kernel
theorem c2711tr_closed : every (GhostNGram.checkLocal c2711M c2711S 2) c2711tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1853221832642) c2711trl c2711trr (by decide +kernel) c2711trl_closed c2711trr_closed
theorem c2711t_closed : every (GhostNGram.checkLocal c2711M c2711S 2) c2711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2128022116693) c2711tl c2711tr (by decide +kernel) c2711tl_closed c2711tr_closed
noncomputable def c2711 : VerifiedNonhalting4 := ⟨c2711M,
  GhostNGram.check_neverHalts c2711M c2711S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2711t_closed)⟩
noncomputable def c2712M : Machine 4 := unpackMachine4 2414955217
noncomputable def c2712tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcd00cc8f0cd0cf043fc103f34cff000304ccf0000c0c0f030fc00cc1
noncomputable def c2712tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3c3f0ffcfcc3ff3fffcff03303ccc0f3e0f3c8f03e3fcf833f3
noncomputable def c2712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2712tl c2712tr
noncomputable def c2712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2712t⟩
theorem c2712tl_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tl.values = true := by
  decide +kernel
theorem c2712tr_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712tr.values = true := by
  decide +kernel
theorem c2712t_closed : every (GhostNGram.checkLocal c2712M c2712S 2) c2712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2712tl c2712tr (by decide +kernel) c2712tl_closed c2712tr_closed
noncomputable def c2712 : VerifiedNonhalting4 := ⟨c2712M,
  GhostNGram.check_neverHalts c2712M c2712S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2712t_closed)⟩
noncomputable def c2713M : Machine 4 := unpackMachine4 15214955217
noncomputable def c2713tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfcd0ff34f0cd003040cc10cf34f3f00ffc0fcf0000c0f0f00cfc0fff0
noncomputable def c2713tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfc3f3ffcfcffff30ccfcff3efc0cc3cf200cc830f23c0f80f33
noncomputable def c2713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65485) c2713tl c2713tr
noncomputable def c2713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c2713t⟩
theorem c2713tl_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713tl.values = true := by
  decide +kernel
theorem c2713tr_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713tr.values = true := by
  decide +kernel
theorem c2713t_closed : every (GhostNGram.checkLocal c2713M c2713S 2) c2713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65485) c2713tl c2713tr (by decide +kernel) c2713tl_closed c2713tr_closed
noncomputable def c2713 : VerifiedNonhalting4 := ⟨c2713M,
  GhostNGram.check_neverHalts c2713M c2713S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2713t_closed)⟩
noncomputable def c2714M : Machine 4 := unpackMachine4 1134971237
noncomputable def c2714tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xffd0ff73fd33f4cc1f307cfd0304cccf33300c00c3030f0330c1
noncomputable def c2714tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33cfcf3fcfb33e3cfbc33f0f8cf2f3c8f320ccb332fcc833e
noncomputable def c2714t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c2714tl c2714tr
noncomputable def c2714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2714t⟩
theorem c2714tl_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tl.values = true := by
  decide +kernel
theorem c2714tr_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714tr.values = true := by
  decide +kernel
theorem c2714t_closed : every (GhostNGram.checkLocal c2714M c2714S 1) c2714t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c2714tl c2714tr (by decide +kernel) c2714tl_closed c2714tr_closed
noncomputable def c2714 : VerifiedNonhalting4 := ⟨c2714M,
  GhostNGram.check_neverHalts c2714M c2714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2714t_closed)⟩
noncomputable def c2715M : Machine 4 := unpackMachine4 1134971257
noncomputable def c2715t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f0c833233c8cfdf3f700100c3c0c0304c32
noncomputable def c2715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2715t⟩
theorem c2715t_closed : every (GhostNGram.checkLocal c2715M c2715S 1) c2715t.values = true := by
  decide +kernel
noncomputable def c2715 : VerifiedNonhalting4 := ⟨c2715M,
  GhostNGram.check_neverHalts c2715M c2715S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2715t_closed)⟩
noncomputable def c2716M : Machine 4 := unpackMachine4 1134971277
noncomputable def c2716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cbcfdc0cb0c100c3c0c0304cfd
noncomputable def c2716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfcf2f0fbf320ccb3323cc8cf2
noncomputable def c2716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2716tl c2716tr
noncomputable def c2716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2716t⟩
theorem c2716tl_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tl.values = true := by
  decide +kernel
theorem c2716tr_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716tr.values = true := by
  decide +kernel
theorem c2716t_closed : every (GhostNGram.checkLocal c2716M c2716S 1) c2716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2716tl c2716tr (by decide +kernel) c2716tl_closed c2716tr_closed
noncomputable def c2716 : VerifiedNonhalting4 := ⟨c2716M,
  GhostNGram.check_neverHalts c2716M c2716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2716t_closed)⟩
noncomputable def c2717M : Machine 4 := unpackMachine4 1134971337
noncomputable def c2717t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfcfd0cc8cf2f0300c100c000c3030cfd
noncomputable def c2717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2717t⟩
theorem c2717t_closed : every (GhostNGram.checkLocal c2717M c2717S 1) c2717t.values = true := by
  decide +kernel
noncomputable def c2717 : VerifiedNonhalting4 := ⟨c2717M,
  GhostNGram.check_neverHalts c2717M c2717S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2717t_closed)⟩
noncomputable def c2718M : Machine 4 := unpackMachine4 1134971357
noncomputable def c2718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc33f3f433233c8c3df0f7c0c00c3c300304cfd
noncomputable def c2718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2718t⟩
theorem c2718t_closed : every (GhostNGram.checkLocal c2718M c2718S 1) c2718t.values = true := by
  decide +kernel
noncomputable def c2718 : VerifiedNonhalting4 := ⟨c2718M,
  GhostNGram.check_neverHalts c2718M c2718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2718t_closed)⟩
noncomputable def c2719M : Machine 4 := unpackMachine4 1134971377
noncomputable def c2719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cccf230fbc3e33f7cfd00c3c0c0304332
noncomputable def c2719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2719t⟩
theorem c2719t_closed : every (GhostNGram.checkLocal c2719M c2719S 1) c2719t.values = true := by
  decide +kernel
noncomputable def c2719 : VerifiedNonhalting4 := ⟨c2719M,
  GhostNGram.check_neverHalts c2719M c2719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2719t_closed)⟩
noncomputable def c2720M : Machine 4 := unpackMachine4 1134971437
noncomputable def c2720t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33233cbc3e0304cfd00c3c30f0f3cfd
noncomputable def c2720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2720t⟩
theorem c2720t_closed : every (GhostNGram.checkLocal c2720M c2720S 1) c2720t.values = true := by
  decide +kernel
noncomputable def c2720 : VerifiedNonhalting4 := ⟨c2720M,
  GhostNGram.check_neverHalts c2720M c2720S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2720t_closed)⟩
noncomputable def c2721M : Machine 4 := unpackMachine4 1134971457
noncomputable def c2721t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cc33233c8c3e0304cfd00c3c3cf007cfd
noncomputable def c2721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2721t⟩
theorem c2721t_closed : every (GhostNGram.checkLocal c2721M c2721S 1) c2721t.values = true := by
  decide +kernel
noncomputable def c2721 : VerifiedNonhalting4 := ⟨c2721M,
  GhostNGram.check_neverHalts c2721M c2721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2721t_closed)⟩
noncomputable def c2722M : Machine 4 := unpackMachine4 1134971477
noncomputable def c2722t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc33233cbc3e33f7cfd00c3c3c0307c32
noncomputable def c2722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2722t⟩
theorem c2722t_closed : every (GhostNGram.checkLocal c2722M c2722S 1) c2722t.values = true := by
  decide +kernel
noncomputable def c2722 : VerifiedNonhalting4 := ⟨c2722M,
  GhostNGram.check_neverHalts c2722M c2722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2722t_closed)⟩
noncomputable def c2723M : Machine 4 := unpackMachine4 1134971497
noncomputable def c2723t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330cc8cf2f0f8cfd00c3c3c0307cfd
noncomputable def c2723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2723t⟩
theorem c2723t_closed : every (GhostNGram.checkLocal c2723M c2723S 1) c2723t.values = true := by
  decide +kernel
noncomputable def c2723 : VerifiedNonhalting4 := ⟨c2723M,
  GhostNGram.check_neverHalts c2723M c2723S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2723t_closed)⟩
noncomputable def c2724M : Machine 4 := unpackMachine4 1134971557
noncomputable def c2724t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330cc8cf2f0f8cfd00c3c3c0307cfd
noncomputable def c2724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2724t⟩
theorem c2724t_closed : every (GhostNGram.checkLocal c2724M c2724S 1) c2724t.values = true := by
  decide +kernel
noncomputable def c2724 : VerifiedNonhalting4 := ⟨c2724M,
  GhostNGram.check_neverHalts c2724M c2724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2724t_closed)⟩
noncomputable def c2725M : Machine 4 := unpackMachine4 1134979217
noncomputable def c2725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cc33233c8c3ef0f4cfd00c3c010307cfd
noncomputable def c2725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2725t⟩
theorem c2725t_closed : every (GhostNGram.checkLocal c2725M c2725S 1) c2725t.values = true := by
  decide +kernel
noncomputable def c2725 : VerifiedNonhalting4 := ⟨c2725M,
  GhostNGram.check_neverHalts c2725M c2725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2725t_closed)⟩
noncomputable def c2726M : Machine 4 := unpackMachine4 1134987217
noncomputable def c2726t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cccf2f0fbcfd00c00c133f4332
noncomputable def c2726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2726t⟩
theorem c2726t_closed : every (GhostNGram.checkLocal c2726M c2726S 1) c2726t.values = true := by
  decide +kernel
noncomputable def c2726 : VerifiedNonhalting4 := ⟨c2726M,
  GhostNGram.check_neverHalts c2726M c2726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2726t_closed)⟩
noncomputable def c2727M : Machine 4 := unpackMachine4 15214995217
noncomputable def c2727t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fccf2f0fbc3333f7cfd00c3c300304332
noncomputable def c2727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2727t⟩
theorem c2727t_closed : every (GhostNGram.checkLocal c2727M c2727S 1) c2727t.values = true := by
  decide +kernel
noncomputable def c2727 : VerifiedNonhalting4 := ⟨c2727M,
  GhostNGram.check_neverHalts c2727M c2727S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2727t_closed)⟩
noncomputable def c2728M : Machine 4 := unpackMachine4 1135011237
noncomputable def c2728tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304fccff300c1c3303cc00c000c03333cc
noncomputable def c2728tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3333cbcf2f0f8f32f3f4332cccbf32
noncomputable def c2728t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2728tl c2728tr
noncomputable def c2728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2728t⟩
theorem c2728tl_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tl.values = true := by
  decide +kernel
theorem c2728tr_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728tr.values = true := by
  decide +kernel
theorem c2728t_closed : every (GhostNGram.checkLocal c2728M c2728S 1) c2728t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2728tl c2728tr (by decide +kernel) c2728tl_closed c2728tr_closed
noncomputable def c2728 : VerifiedNonhalting4 := ⟨c2728M,
  GhostNGram.check_neverHalts c2728M c2728S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2728t_closed)⟩
noncomputable def c2729M : Machine 4 := unpackMachine4 1135011337
noncomputable def c2729tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc8f0fd3f3f4fffd0cf303fcc000c00c3003c3000c1
noncomputable def c2729tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff3ff0cfff33fcfccff3e0f3c8f03e3f0fbf033
noncomputable def c2729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12530) c2729tl c2729tr
noncomputable def c2729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2729t⟩
theorem c2729tl_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tl.values = true := by
  decide +kernel
theorem c2729tr_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729tr.values = true := by
  decide +kernel
theorem c2729t_closed : every (GhostNGram.checkLocal c2729M c2729S 2) c2729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12530) c2729tl c2729tr (by decide +kernel) c2729tl_closed c2729tr_closed
noncomputable def c2729 : VerifiedNonhalting4 := ⟨c2729M,
  GhostNGram.check_neverHalts c2729M c2729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2729t_closed)⟩
noncomputable def c2730M : Machine 4 := unpackMachine4 1135011437
noncomputable def c2730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3333cbc3ef3f40c133f43323ff3cfc0ff3c3c00c3c3033f3ffc
noncomputable def c2730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2730t⟩
theorem c2730t_closed : every (GhostNGram.checkLocal c2730M c2730S 1) c2730t.values = true := by
  decide +kernel
noncomputable def c2730 : VerifiedNonhalting4 := ⟨c2730M,
  GhostNGram.check_neverHalts c2730M c2730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2730t_closed)⟩
noncomputable def c2731M : Machine 4 := unpackMachine4 1135011457
noncomputable def c2731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3ef0cfcfd0cc8cf2fff00c100c03fc3ff0cfd
noncomputable def c2731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2731t⟩
theorem c2731t_closed : every (GhostNGram.checkLocal c2731M c2731S 1) c2731t.values = true := by
  decide +kernel
noncomputable def c2731 : VerifiedNonhalting4 := ⟨c2731M,
  GhostNGram.check_neverHalts c2731M c2731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2731t_closed)⟩
noncomputable def c2732M : Machine 4 := unpackMachine4 2478883257
noncomputable def c2732tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3070c1330400100c3030c0300c1
noncomputable def c2732tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c8f32fcc8332c0c8c32f0cb332
noncomputable def c2732tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2732tll c2732tlr
noncomputable def c2732trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff8cfef3f8f3ef0f833eccfbf3e
noncomputable def c2732trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333ccf33ffbffef0cfcf3
noncomputable def c2732tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13310) c2732trl c2732trr
noncomputable def c2732t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2732tl c2732tr
noncomputable def c2732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2732t⟩
theorem c2732tll_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tll.values = true := by
  decide +kernel
theorem c2732tlr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tlr.values = true := by
  decide +kernel
theorem c2732tl_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2732tll c2732tlr (by decide +kernel) c2732tll_closed c2732tlr_closed
theorem c2732trl_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732trl.values = true := by
  decide +kernel
theorem c2732trr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732trr.values = true := by
  decide +kernel
theorem c2732tr_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13310) c2732trl c2732trr (by decide +kernel) c2732trl_closed c2732trr_closed
theorem c2732t_closed : every (GhostNGram.checkLocal c2732M c2732S 1) c2732t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2732tl c2732tr (by decide +kernel) c2732tl_closed c2732tr_closed
noncomputable def c2732 : VerifiedNonhalting4 := ⟨c2732M,
  GhostNGram.check_neverHalts c2732M c2732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2732t_closed)⟩
noncomputable def c2733M : Machine 4 := unpackMachine4 2478883457
noncomputable def c2733tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x332c304cc1f304c0100c3030c0f00c1
noncomputable def c2733tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfb03ef0fbcf23ccbf3233c803e
noncomputable def c2733tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2733tll c2733tlr
noncomputable def c2733trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xffef3f83fecffb0fe3cfbf3e03f8cfe
noncomputable def c2733trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc0f333fcf330cfc3333ccc0f
noncomputable def c2733tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2733trl c2733trr
noncomputable def c2733t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13118) c2733tl c2733tr
noncomputable def c2733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2733t⟩
theorem c2733tll_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733tll.values = true := by
  decide +kernel
theorem c2733tlr_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733tlr.values = true := by
  decide +kernel
theorem c2733tl_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2733tll c2733tlr (by decide +kernel) c2733tll_closed c2733tlr_closed
theorem c2733trl_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733trl.values = true := by
  decide +kernel
theorem c2733trr_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733trr.values = true := by
  decide +kernel
theorem c2733tr_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2733trl c2733trr (by decide +kernel) c2733trl_closed c2733trr_closed
theorem c2733t_closed : every (GhostNGram.checkLocal c2733M c2733S 1) c2733t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13118) c2733tl c2733tr (by decide +kernel) c2733tl_closed c2733tr_closed
noncomputable def c2733 : VerifiedNonhalting4 := ⟨c2733M,
  GhostNGram.check_neverHalts c2733M c2733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2733t_closed)⟩
noncomputable def c2734M : Machine 4 := unpackMachine4 3758883217
noncomputable def c2734t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0ff0f8cfef3fbc320cc80c100c300130c8cf2
noncomputable def c2734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2734t⟩
theorem c2734t_closed : every (GhostNGram.checkLocal c2734M c2734S 1) c2734t.values = true := by
  decide +kernel
noncomputable def c2734 : VerifiedNonhalting4 := ⟨c2734M,
  GhostNGram.check_neverHalts c2734M c2734S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2734t_closed)⟩
noncomputable def c2735M : Machine 4 := unpackMachine4 8878883337
noncomputable def c2735t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc0ff0f8cfef3f80c10cc8c0c00c000cf030cf2
noncomputable def c2735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2735t⟩
theorem c2735t_closed : every (GhostNGram.checkLocal c2735M c2735S 1) c2735t.values = true := by
  decide +kernel
noncomputable def c2735 : VerifiedNonhalting4 := ⟨c2735M,
  GhostNGram.check_neverHalts c2735M c2735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2735t_closed)⟩
noncomputable def c2736M : Machine 4 := unpackMachine4 8878883397
noncomputable def c2736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c833203cbc0c00c000c30300c1
noncomputable def c2736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c00f303c033f0f8cfef3fbc33
noncomputable def c2736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c2736tl c2736tr
noncomputable def c2736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2736t⟩
theorem c2736tl_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tl.values = true := by
  decide +kernel
theorem c2736tr_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736tr.values = true := by
  decide +kernel
theorem c2736t_closed : every (GhostNGram.checkLocal c2736M c2736S 1) c2736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c2736tl c2736tr (by decide +kernel) c2736tl_closed c2736tr_closed
noncomputable def c2736 : VerifiedNonhalting4 := ⟨c2736M,
  GhostNGram.check_neverHalts c2736M c2736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2736t_closed)⟩
noncomputable def c2737M : Machine 4 := unpackMachine4 8878883537
noncomputable def c2737tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33203043c13ff3cfc0ff3ffc03f0f3cfcf0c3c00c03f0f0f0cfc
noncomputable def c2737tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccfffcff33f3cfc0ffffbcfe3ffbf3e3fcbc3e33fbc33
noncomputable def c2737t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2737tl c2737tr
noncomputable def c2737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2737t⟩
theorem c2737tl_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tl.values = true := by
  decide +kernel
theorem c2737tr_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737tr.values = true := by
  decide +kernel
theorem c2737t_closed : every (GhostNGram.checkLocal c2737M c2737S 1) c2737t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2737tl c2737tr (by decide +kernel) c2737tl_closed c2737tr_closed
noncomputable def c2737 : VerifiedNonhalting4 := ⟨c2737M,
  GhostNGram.check_neverHalts c2737M c2737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2737t_closed)⟩
noncomputable def c2738M : Machine 4 := unpackMachine4 8878883597
noncomputable def c2738tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3efcf8cf203043320fc833c3cf0c3c00c0330f0f3f3c
noncomputable def c2738tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff03ff0f033ff3303cfffef3f8ffef0cfcf3
noncomputable def c2738t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2738tl c2738tr
noncomputable def c2738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2738t⟩
theorem c2738tl_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tl.values = true := by
  decide +kernel
theorem c2738tr_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738tr.values = true := by
  decide +kernel
theorem c2738t_closed : every (GhostNGram.checkLocal c2738M c2738S 1) c2738t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2738tl c2738tr (by decide +kernel) c2738tl_closed c2738tr_closed
noncomputable def c2738 : VerifiedNonhalting4 := ⟨c2738M,
  GhostNGram.check_neverHalts c2738M c2738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2738t_closed)⟩
noncomputable def c2739M : Machine 4 := unpackMachine4 15278899217
noncomputable def c2739tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303230c8ccdf33403203070c100c3c30000700d
noncomputable def c2739tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffc3e33fbcfefcc8cf20ccb3323ccbcf2
noncomputable def c2739t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2739tl c2739tr
noncomputable def c2739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2739t⟩
theorem c2739tl_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tl.values = true := by
  decide +kernel
theorem c2739tr_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739tr.values = true := by
  decide +kernel
theorem c2739t_closed : every (GhostNGram.checkLocal c2739M c2739S 1) c2739t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2739tl c2739tr (by decide +kernel) c2739tl_closed c2739tr_closed
noncomputable def c2739 : VerifiedNonhalting4 := ⟨c2739M,
  GhostNGram.check_neverHalts c2739M c2739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2739t_closed)⟩
noncomputable def c2740M : Machine 4 := unpackMachine4 15278907217
noncomputable def c2740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3233c8332ccc8f32c304ccd00c3c300307ccd
noncomputable def c2740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0fcc33f0ccc3fc3f8cfec0fbc3e03fbcfe
noncomputable def c2740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2740tl c2740tr
noncomputable def c2740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2740t⟩
theorem c2740tl_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tl.values = true := by
  decide +kernel
theorem c2740tr_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740tr.values = true := by
  decide +kernel
theorem c2740t_closed : every (GhostNGram.checkLocal c2740M c2740S 1) c2740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2740tl c2740tr (by decide +kernel) c2740tl_closed c2740tr_closed
noncomputable def c2740 : VerifiedNonhalting4 := ⟨c2740M,
  GhostNGram.check_neverHalts c2740M c2740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2740t_closed)⟩
noncomputable def c2741M : Machine 4 := unpackMachine4 15278915217
noncomputable def c2741tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x332cccb0cd3337ccd03070c100c0c30f0c00cd
noncomputable def c2741tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc3300ff03ff0f8cfefcc8cf2f3cbcfe
noncomputable def c2741t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2741tl c2741tr
noncomputable def c2741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2741t⟩
theorem c2741tl_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tl.values = true := by
  decide +kernel
theorem c2741tr_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741tr.values = true := by
  decide +kernel
theorem c2741t_closed : every (GhostNGram.checkLocal c2741M c2741S 1) c2741t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2741tl c2741tr (by decide +kernel) c2741tl_closed c2741tr_closed
noncomputable def c2741 : VerifiedNonhalting4 := ⟨c2741M,
  GhostNGram.check_neverHalts c2741M c2741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2741t_closed)⟩
noncomputable def c2742M : Machine 4 := unpackMachine4 15278939217
noncomputable def c2742tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1ef7c21083d3b5f08420f5af7c21083d000e3c4a0d4003c210835000f28420d4076c21083d00010842074000421020100012840805f5b800018000000000601b5b80001800000000c804000625081d
noncomputable def c2742tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1efa8003c5d7bde01e2554eda8003c5d01da01e2555af78f1283d7bde3c4a0f5af780789557bdf89420f4ed7e25083d6bdf89420f5ef7ca1083d3b5f28420f5af7ca1083d01db89420f4ed78f1283d
noncomputable def c2742tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 31887263805) c2742tll c2742tlr
noncomputable def c2742trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xed7ca107c27bdf0841f08076ca107c23b5f0841f09ef78009aae01db0841f09af7c2107c201da0026ab8003c210692000f2841a49ef7800058e00010810e08076800058e000e000da49af78009aae
noncomputable def c2742trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1efa8000ba77bd6000120ceda8000ba77bde000df89af780787ca7bde01e1f28ed580004836bde3c49f09ef7e2507c23b5e3c49f08ed7e2507c27bdf2841f08076e2507c26bdf8941f09ef78f127c2
noncomputable def c2742tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1853221832642) c2742trl c2742trr
noncomputable def c2742t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410498) c2742tl c2742tr
noncomputable def c2742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x1e07896250942108400018000), (unpackWindows 8 3 5 0x7bea76d5ef7b5ef3b5e03b40038000), c2742t⟩
theorem c2742tll_closed : every (GhostNGram.checkLocal c2742M c2742S 2) c2742tll.values = true := by
  decide +kernel
theorem c2742tlr_closed : every (GhostNGram.checkLocal c2742M c2742S 2) c2742tlr.values = true := by
  decide +kernel
theorem c2742tl_closed : every (GhostNGram.checkLocal c2742M c2742S 2) c2742tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 31887263805) c2742tll c2742tlr (by decide +kernel) c2742tll_closed c2742tlr_closed
theorem c2742trl_closed : every (GhostNGram.checkLocal c2742M c2742S 2) c2742trl.values = true := by
  decide +kernel
theorem c2742trr_closed : every (GhostNGram.checkLocal c2742M c2742S 2) c2742trr.values = true := by
  decide +kernel
theorem c2742tr_closed : every (GhostNGram.checkLocal c2742M c2742S 2) c2742tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1853221832642) c2742trl c2742trr (by decide +kernel) c2742trl_closed c2742trr_closed
theorem c2742t_closed : every (GhostNGram.checkLocal c2742M c2742S 2) c2742t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410498) c2742tl c2742tr (by decide +kernel) c2742tl_closed c2742tr_closed
noncomputable def c2742 : VerifiedNonhalting4 := ⟨c2742M,
  GhostNGram.check_neverHalts c2742M c2742S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2742t_closed)⟩
noncomputable def c2743M : Machine 4 := unpackMachine4 15278979217
noncomputable def c2743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff3fbc33f0f8cf230f8cfef3f7c3d33f7c0100c3c300304332
noncomputable def c2743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2743t⟩
theorem c2743t_closed : every (GhostNGram.checkLocal c2743M c2743S 1) c2743t.values = true := by
  decide +kernel
noncomputable def c2743 : VerifiedNonhalting4 := ⟨c2743M,
  GhostNGram.check_neverHalts c2743M c2743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2743t_closed)⟩
noncomputable def c2744M : Machine 4 := unpackMachine4 15278987217
noncomputable def c2744t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3ff0f8cfef3fbcfd0cc80c100c3c3033f4cf2
noncomputable def c2744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2744t⟩
theorem c2744t_closed : every (GhostNGram.checkLocal c2744M c2744S 1) c2744t.values = true := by
  decide +kernel
noncomputable def c2744 : VerifiedNonhalting4 := ⟨c2744M,
  GhostNGram.check_neverHalts c2744M c2744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2744t_closed)⟩
noncomputable def c2745M : Machine 4 := unpackMachine4 15278995217
noncomputable def c2745t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cfc3ff0f8cfef3fbcfd0cc80c100c3c3033f4cf2
noncomputable def c2745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2745t⟩
theorem c2745t_closed : every (GhostNGram.checkLocal c2745M c2745S 1) c2745t.values = true := by
  decide +kernel
noncomputable def c2745 : VerifiedNonhalting4 := ⟨c2745M,
  GhostNGram.check_neverHalts c2745M c2745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2745t_closed)⟩
noncomputable def c2746M : Machine 4 := unpackMachine4 16558883217
noncomputable def c2746t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffc3e33fbcfe0cc8cf200c3c010304c3e
noncomputable def c2746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2746t⟩
theorem c2746t_closed : every (GhostNGram.checkLocal c2746M c2746S 1) c2746t.values = true := by
  decide +kernel
noncomputable def c2746 : VerifiedNonhalting4 := ⟨c2746M,
  GhostNGram.check_neverHalts c2746M c2746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2746t_closed)⟩
noncomputable def c2747M : Machine 4 := unpackMachine4 21678883337
noncomputable def c2747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc8cf2ff33ccc3f300c1fc3030c3c30c0c00c000cf030ccc
noncomputable def c2747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3ffffff0ffcf3ffcff3ff0ccffefff8cfef0fbf3ef3fbf33
noncomputable def c2747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2747tl c2747tr
noncomputable def c2747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2747t⟩
theorem c2747tl_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tl.values = true := by
  decide +kernel
theorem c2747tr_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747tr.values = true := by
  decide +kernel
theorem c2747t_closed : every (GhostNGram.checkLocal c2747M c2747S 1) c2747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2747tl c2747tr (by decide +kernel) c2747tl_closed c2747tr_closed
noncomputable def c2747 : VerifiedNonhalting4 := ⟨c2747M,
  GhostNGram.check_neverHalts c2747M c2747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2747t_closed)⟩
noncomputable def c2748M : Machine 4 := unpackMachine4 21678883397
noncomputable def c2748tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3cf8c3ef0f8cf20cc80f23fc80c13f33fcc333003003c00ccf3303c1
noncomputable def c2748tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffffcffcff0cffff3f0fcf3ffccfc330cccffe33fbcfefffbcf3
noncomputable def c2748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2748tl c2748tr
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2748t⟩
theorem c2748tl_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tl.values = true := by
  decide +kernel
theorem c2748tr_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748tr.values = true := by
  decide +kernel
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 1) c2748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2748tl c2748tr (by decide +kernel) c2748tl_closed c2748tr_closed
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 21678883537
noncomputable def c2749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccbffc03043c1f3f03fc00c03f033f0ffc
noncomputable def c2749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3ffcfe3fcbc3e33fbffe
noncomputable def c2749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2749tl c2749tr
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2749t⟩
theorem c2749tl_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tl.values = true := by
  decide +kernel
theorem c2749tr_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749tr.values = true := by
  decide +kernel
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 1) c2749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2749tl c2749tr (by decide +kernel) c2749tl_closed c2749tr_closed
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 21678883597
noncomputable def c2750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c83f203043c10cc83fc3ff0cfc00c03f0f3f3ffc
noncomputable def c2750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0ffcff0fffffef0cfcfef0f8cfe3ff83f3
noncomputable def c2750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4082) c2750tl c2750tr
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2750t⟩
theorem c2750tl_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tl.values = true := by
  decide +kernel
theorem c2750tr_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tr.values = true := by
  decide +kernel
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4082) c2750tl c2750tr (by decide +kernel) c2750tl_closed c2750tr_closed
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 2542883257
noncomputable def c2751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200cb03230c80c100c300c00070c1
noncomputable def c2751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0fbc33333ccf2ccc8f32fccbcf2
noncomputable def c2751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2751tl c2751tr
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2751t⟩
theorem c2751tl_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tl.values = true := by
  decide +kernel
theorem c2751tr_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tr.values = true := by
  decide +kernel
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2751tl c2751tr (by decide +kernel) c2751tl_closed c2751tr_closed
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 2542883457
noncomputable def c2752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc8332ccc8f3230040c100c003cc0f30c1
noncomputable def c2752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33c0cfc33cccff0f8c33f3c803ec0fbc33
noncomputable def c2752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2752tl c2752tr
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2752t⟩
theorem c2752tl_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tl.values = true := by
  decide +kernel
theorem c2752tr_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752tr.values = true := by
  decide +kernel
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 1) c2752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2752tl c2752tr (by decide +kernel) c2752tl_closed c2752tr_closed
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 3822891217
noncomputable def c2753t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccff0f8cf2f3cbc333cc8332cccb0c100c00c1c037f32
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2753t⟩
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 1) c2753t.values = true := by
  decide +kernel
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 8942883237
noncomputable def c2754tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0303f0cfc0c0cccc00f000c30300cc30f0
noncomputable def c2754tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3320f04fc1ff04cc13c33f0c0307cc1
noncomputable def c2754tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 780) c2754tll c2754tlr
noncomputable def c2754trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cfffef0cff333cfbf3e3fcbc3e0cfbcfe
noncomputable def c2754trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3ff0f3fcfff3f03cccf
noncomputable def c2754tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2754trl c2754trr
noncomputable def c2754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2754tl c2754tr
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2754t⟩
theorem c2754tll_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tll.values = true := by
  decide +kernel
theorem c2754tlr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tlr.values = true := by
  decide +kernel
theorem c2754tl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 780) c2754tll c2754tlr (by decide +kernel) c2754tll_closed c2754tlr_closed
theorem c2754trl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754trl.values = true := by
  decide +kernel
theorem c2754trr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754trr.values = true := by
  decide +kernel
theorem c2754tr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2754trl c2754trr (by decide +kernel) c2754trl_closed c2754trr_closed
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2754tl c2754tr (by decide +kernel) c2754tl_closed c2754tr_closed
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 8942883257
noncomputable def c2755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff0ccccff3cbf3233cbc3e0cc80c1c304f0c00c030cfc30f32
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2755t⟩
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  decide +kernel
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 8942883277
noncomputable def c2756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccb0c10ccb3323c33f0c00c030ccc300c1
noncomputable def c2756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccff0fbc33333fcf203cb0f233c8c3e
noncomputable def c2756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2756tl c2756tr
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2756t⟩
theorem c2756tl_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tl.values = true := by
  decide +kernel
theorem c2756tr_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756tr.values = true := by
  decide +kernel
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 1) c2756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2756tl c2756tr (by decide +kernel) c2756tl_closed c2756tr_closed
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 8942883297
noncomputable def c2757tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x304f0cfc33c0c00c0330303030c
noncomputable def c2757tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cfffec0cff3e33c8ff2f0fbcfe
noncomputable def c2757tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2757tll c2757tlr
noncomputable def c2757tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccff03ff0ff33cff30fcf3f333cff3303cf0f3f3cfff3
noncomputable def c2757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13107) c2757tl c2757tr
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2757t⟩
theorem c2757tll_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tll.values = true := by
  decide +kernel
theorem c2757tlr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tlr.values = true := by
  decide +kernel
theorem c2757tl_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2757tll c2757tlr (by decide +kernel) c2757tll_closed c2757tlr_closed
theorem c2757tr_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757tr.values = true := by
  decide +kernel
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 1) c2757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13107) c2757tl c2757tr (by decide +kernel) c2757tl_closed c2757tr_closed
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 8942883337
noncomputable def c2758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fcbc3e030433233c830c3c30c0c00c000cf033f0c
noncomputable def c2758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcffc3cccff33fcf3ffcfc33f3fbffefccfc0f
noncomputable def c2758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2758tl c2758tr
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2758t⟩
theorem c2758tl_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tl.values = true := by
  decide +kernel
theorem c2758tr_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tr.values = true := by
  decide +kernel
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2758tl c2758tr (by decide +kernel) c2758tl_closed c2758tr_closed
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 8942883377
noncomputable def c2759tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x323c33f0c0307c0c00c0330303030c
noncomputable def c2759tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcbcf23fcbf32f0c83323cc8cf2
noncomputable def c2759tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2759tll c2759tlr
noncomputable def c2759trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3330cfc333ccfcfe30fbc3efcfbffe
noncomputable def c2759trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3c0cfffcfc0ffc3cccf
noncomputable def c2759tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c2759trl c2759trr
noncomputable def c2759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 62) c2759tl c2759tr
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2759t⟩
theorem c2759tll_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tll.values = true := by
  decide +kernel
theorem c2759tlr_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tlr.values = true := by
  decide +kernel
theorem c2759tl_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2759tll c2759tlr (by decide +kernel) c2759tll_closed c2759tlr_closed
theorem c2759trl_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759trl.values = true := by
  decide +kernel
theorem c2759trr_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759trr.values = true := by
  decide +kernel
theorem c2759tr_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c2759trl c2759trr (by decide +kernel) c2759trl_closed c2759trr_closed
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 62) c2759tl c2759tr (by decide +kernel) c2759tl_closed c2759tr_closed
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 8942883397
noncomputable def c2760tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ffefcfbcfe3fc833233cbc3efc3030c3c30c0c00c000cf0300c1
noncomputable def c2760tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf333fc0ffc3fccf003c3f3ffcc0f3f0cff33f3ccc0f
noncomputable def c2760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c2760tl c2760tr
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2760t⟩
theorem c2760tl_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tl.values = true := by
  decide +kernel
theorem c2760tr_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760tr.values = true := by
  decide +kernel
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 1) c2760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c2760tl c2760tr (by decide +kernel) c2760tl_closed c2760tr_closed
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 8942883457
noncomputable def c2761tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f013cf3f3cf007c3c00c033030f033c
noncomputable def c2761tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f8cf23fcbfc13307cc13f04332
noncomputable def c2761tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2761tll c2761tlr
noncomputable def c2761trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0cff3333cfcfe0cf8f3efcfbffe
noncomputable def c2761trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccfffcfc0ffc3fccf
noncomputable def c2761tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2761trl c2761trr
noncomputable def c2761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2761tl c2761tr
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2761t⟩
theorem c2761tll_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tll.values = true := by
  decide +kernel
theorem c2761tlr_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tlr.values = true := by
  decide +kernel
theorem c2761tl_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2761tll c2761tlr (by decide +kernel) c2761tll_closed c2761tlr_closed
theorem c2761trl_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761trl.values = true := by
  decide +kernel
theorem c2761trr_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761trr.values = true := by
  decide +kernel
theorem c2761tr_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2761trl c2761trr (by decide +kernel) c2761trl_closed c2761trr_closed
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 1) c2761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2761tl c2761tr (by decide +kernel) c2761tl_closed c2761tr_closed
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 8942883477
noncomputable def c2762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccff3cbc3ef0cc0c10cc8f3c00c033cfcf0cf2
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2762t⟩
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 1) c2762t.values = true := by
  decide +kernel
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 8942883497
noncomputable def c2763tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfbcfe3fc833233cbc3efcf033c3cf0c3c00c0330f0f00c1
noncomputable def c2763tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccffc3cccf0f3cff3ffcccf3f0cff33f3cfc0f
noncomputable def c2763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2763tl c2763tr
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2763t⟩
theorem c2763tl_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tl.values = true := by
  decide +kernel
theorem c2763tr_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763tr.values = true := by
  decide +kernel
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 1) c2763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2763tl c2763tr (by decide +kernel) c2763tl_closed c2763tr_closed
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 8942883537
noncomputable def c2764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf07ffc03043fc33f3cfc3ff3f3c0cf0f3c30f003003c03f0f0f00fc
noncomputable def c2764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3fccf3f3ff0fffcfc0f333ff33fffbc33fcf8cf23fcbc3ef3fbcf3
noncomputable def c2764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2764tl c2764tr
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2764t⟩
theorem c2764tl_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tl.values = true := by
  decide +kernel
theorem c2764tr_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764tr.values = true := by
  decide +kernel
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2764tl c2764tr (by decide +kernel) c2764tl_closed c2764tr_closed
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 8942883577
noncomputable def c2765tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfbc3e3cf8ff203c8cf230f80c13cf3f3cf0f003000f0c3c0cf0332
noncomputable def c2765tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcff33cfcffc3fc0f3c3cccfffcff33f3cfffe33fbcfef0ccc0f
noncomputable def c2765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2765tl c2765tr
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2765t⟩
theorem c2765tl_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tl.values = true := by
  decide +kernel
theorem c2765tr_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765tr.values = true := by
  decide +kernel
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 1) c2765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2765tl c2765tr (by decide +kernel) c2765tl_closed c2765tr_closed
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 8942883597
noncomputable def c2766tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcfbcfe3fc833233cbc3efcf033c3cf0c3c00c0330f0f00c1
noncomputable def c2766tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccffc3c0cff33c3f3ffcc0f3f0cff33f3cfc0f
noncomputable def c2766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16382) c2766tl c2766tr
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2766t⟩
theorem c2766tl_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tl.values = true := by
  decide +kernel
theorem c2766tr_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766tr.values = true := by
  decide +kernel
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 1) c2766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16382) c2766tl c2766tr (by decide +kernel) c2766tl_closed c2766tr_closed
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 15342883237
noncomputable def c2767tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf23ccbf320cc8cc1f3073320304cccf33300c00c3030f0330c1
noncomputable def c2767tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffccfff3ff3ff33cff3ef0cf33ef0f833e3cfbcf3
noncomputable def c2767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2767tl c2767tr
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2767t⟩
theorem c2767tl_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tl.values = true := by
  decide +kernel
theorem c2767tr_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767tr.values = true := by
  decide +kernel
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 1) c2767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2767tl c2767tr (by decide +kernel) c2767tl_closed c2767tr_closed
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 15342883257
noncomputable def c2768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcff33cbc3ef0ccc32f0cb00100c3c0c0304332
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2768t⟩
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 1) c2768t.values = true := by
  decide +kernel
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 15342883277
noncomputable def c2769tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc8c32f0cb0c100c3c0c0307032
noncomputable def c2769tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3333ffcf23ccbf3233cbc3e
noncomputable def c2769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13106) c2769tl c2769tr
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2769t⟩
theorem c2769tl_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tl.values = true := by
  decide +kernel
theorem c2769tr_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769tr.values = true := by
  decide +kernel
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 1) c2769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13106) c2769tl c2769tr (by decide +kernel) c2769tl_closed c2769tr_closed
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 15342883337
noncomputable def c2770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fccf2f0fbc33f0300c100c000c3030332
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2770t⟩
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 1) c2770t.values = true := by
  decide +kernel
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 15342883377
noncomputable def c2771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3ef0cccff0cc8cf200c3c0c0304c3e
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2771t⟩
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 1) c2771t.values = true := by
  decide +kernel
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 15342883457
noncomputable def c2772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3fcc3ef0fbc33030433200c3c3cf004cf2
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2772t⟩
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 1) c2772t.values = true := by
  decide +kernel
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 15342883477
noncomputable def c2773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffc3ef0cccfff0c833200c3c3c0304cf2
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2773t⟩
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 1) c2773t.values = true := by
  decide +kernel
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 15342883497
noncomputable def c2774t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fbc3333fc33200c3c3c0304cf2
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2774t⟩
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 1) c2774t.values = true := by
  decide +kernel
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 15342883537
noncomputable def c2775tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x8adeddd5b322b7833b6cc000eddd6710f15eeaddbc3c579db76f0003833b9c401e356eeab0000677399c3c6e00032900006e731800000000060000056731800001bace670078edbbaac
noncomputable def c2775tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf15eeb37cf3c579dcdf3cf158000483000e000e248003ce6389201e20026ebc078800058e01e359cd63800000643820000000c8040004e6320100013190e08078ee7358e
noncomputable def c2775t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346578396) c2775tl c2775tr
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x19dedbbab760065bbae773dd67b9ceb39e76ddd5b398c0018000), (unpackWindows 4 3 5 0x1e278ac0038000), c2775t⟩
theorem c2775tl_closed : every (GhostNGram.checkLocal c2775M c2775S 2) c2775tl.values = true := by
  decide +kernel
theorem c2775tr_closed : every (GhostNGram.checkLocal c2775M c2775S 2) c2775tr.values = true := by
  decide +kernel
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 2) c2775t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346578396) c2775tl c2775tr (by decide +kernel) c2775tl_closed c2775tr_closed
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 15342883597
noncomputable def c2776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fbc3333fc33200c3c3c0304cf2
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2776t⟩
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 1) c2776t.values = true := by
  decide +kernel
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 21742883237
noncomputable def c2777tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc304fccff300c1c3303cc00c000c03333cc
noncomputable def c2777tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfff0fbc3333fccf2ccc8f32fccbcf2
noncomputable def c2777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2777tl c2777tr
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2777t⟩
theorem c2777tl_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tl.values = true := by
  decide +kernel
theorem c2777tr_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777tr.values = true := by
  decide +kernel
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 1) c2777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2777tl c2777tr (by decide +kernel) c2777tl_closed c2777tr_closed
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part137
