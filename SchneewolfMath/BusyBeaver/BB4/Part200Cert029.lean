import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part200
noncomputable def c2526M : Machine 4 := unpackMachine4 21379063457
noncomputable def c2526tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3fff03ffccfff0cffc03ff30ffcf3ff0f3fc0cff333fc30ff0003000ff303fcf0ff3f3fc
noncomputable def c2526tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cf3433cdccf34f0cd0c33730cdfc334c0cd30037c00dc03c40031c00c400f1c0037c0cd
noncomputable def c2526tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2526tll c2526tlr
noncomputable def c2526trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfcf33f33cfcfc3f3c0fccc3f30cfcfc3f2c0fc8c3f2f03c800f2c03c8c0f200fc803f3
noncomputable def c2526trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3ffccffcf3fffc3ff30ff3c3fc33fffffcf3ff33ffcfcff3c3fcccff30ffcc30ff
noncomputable def c2526tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c2526trl c2526trr
noncomputable def c2526t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259021) c2526tl c2526tr
noncomputable def c2526S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2526t⟩
theorem c2526tll_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tll.values = true := by
  decide +kernel
theorem c2526tlr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tlr.values = true := by
  decide +kernel
theorem c2526tl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2526tll c2526tlr (by decide +kernel) c2526tll_closed c2526tlr_closed
theorem c2526trl_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526trl.values = true := by
  decide +kernel
theorem c2526trr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526trr.values = true := by
  decide +kernel
theorem c2526tr_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c2526trl c2526trr (by decide +kernel) c2526trl_closed c2526trr_closed
theorem c2526t_closed : every (GhostNGram.checkLocal c2526M c2526S 2) c2526t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259021) c2526tl c2526tr (by decide +kernel) c2526tl_closed c2526tr_closed
noncomputable def c2526 : VerifiedNonhalting4 := ⟨c2526M,
  GhostNGram.check_neverHalts c2526M c2526S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2526t_closed)⟩
noncomputable def c2527M : Machine 4 := unpackMachine4 21379079457
noncomputable def c2527tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd03c43f13334ff000c0cf00fc03fc
noncomputable def c2527tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfff33fc3ffcffc0ff0fc83f3c0ff0ff
noncomputable def c2527t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2527tl c2527tr
noncomputable def c2527S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c2527t⟩
theorem c2527tl_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tl.values = true := by
  decide +kernel
theorem c2527tr_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527tr.values = true := by
  decide +kernel
theorem c2527t_closed : every (GhostNGram.checkLocal c2527M c2527S 1) c2527t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2527tl c2527tr (by decide +kernel) c2527tl_closed c2527tr_closed
noncomputable def c2527 : VerifiedNonhalting4 := ⟨c2527M,
  GhostNGram.check_neverHalts c2527M c2527S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2527t_closed)⟩
noncomputable def c2528M : Machine 4 := unpackMachine4 21382247477
noncomputable def c2528tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cffc0fff00ffcc3ff0cffcc03f0c0fc000c0c030003f3c0fc
noncomputable def c2528tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0fc803f2c0fc8c3f2c03c430f13fff3fffc003c730f1
noncomputable def c2528tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c2528tll c2528tlr
noncomputable def c2528trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf33ce3cf3bf3ce30f3bc3cecc03803cec0f3833ce
noncomputable def c2528trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcffc33ffccffcf3ffcffccfff333fcfcff30ffcffff3
noncomputable def c2528tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c2528trl c2528trr
noncomputable def c2528t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2528tl c2528tr
noncomputable def c2528S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2528t⟩
theorem c2528tll_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tll.values = true := by
  decide +kernel
theorem c2528tlr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tlr.values = true := by
  decide +kernel
theorem c2528tl_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c2528tll c2528tlr (by decide +kernel) c2528tll_closed c2528tlr_closed
theorem c2528trl_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528trl.values = true := by
  decide +kernel
theorem c2528trr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528trr.values = true := by
  decide +kernel
theorem c2528tr_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c2528trl c2528trr (by decide +kernel) c2528trl_closed c2528trr_closed
theorem c2528t_closed : every (GhostNGram.checkLocal c2528M c2528S 2) c2528t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2528tl c2528tr (by decide +kernel) c2528tl_closed c2528tr_closed
noncomputable def c2528 : VerifiedNonhalting4 := ⟨c2528M,
  GhostNGram.check_neverHalts c2528M c2528S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2528t_closed)⟩
noncomputable def c2529M : Machine 4 := unpackMachine4 21420647477
noncomputable def c2529t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffccfff3ffffef3f8ffe0fcfc3ef0c83f2fff00300ff0ffc03c4cfe
noncomputable def c2529S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2529t⟩
theorem c2529t_closed : every (GhostNGram.checkLocal c2529M c2529S 1) c2529t.values = true := by
  decide +kernel
noncomputable def c2529 : VerifiedNonhalting4 := ⟨c2529M,
  GhostNGram.check_neverHalts c2529M c2529S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2529t_closed)⟩
noncomputable def c2530M : Machine 4 := unpackMachine4 22659055297
noncomputable def c2530t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff3ffc0ff0fcc03f33fc3f10f343cc00c00cc03c43f2
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c2530t⟩
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  decide +kernel
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 22659119217
noncomputable def c2531tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3f20ccc3cd00c00f13334fcd
noncomputable def c2531tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffcff3ffff3f3fcfc3f0cfccff
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c2531t⟩
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tl.values = true := by
  decide +kernel
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531tr.values = true := by
  decide +kernel
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 1) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 22659135237
noncomputable def c2532tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3333cc3cf33c0cc000c3000c3033033cc
noncomputable def c2532tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fff43ffdcfff4cffdc03c40ffdc3ff7cffd
noncomputable def c2532tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2532tll c2532tlr
noncomputable def c2532tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfcfff33ff3cffffff3cffccfff30cfffcff3c3fcccff3f0fc803f2c0fc8c3f203fcc3ff3
noncomputable def c2532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c2532tl c2532tr
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2532t⟩
theorem c2532tll_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tll.values = true := by
  decide +kernel
theorem c2532tlr_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tlr.values = true := by
  decide +kernel
theorem c2532tl_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2532tll c2532tlr (by decide +kernel) c2532tll_closed c2532tlr_closed
theorem c2532tr_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532tr.values = true := by
  decide +kernel
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 2) c2532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c2532tl c2532tr (by decide +kernel) c2532tl_closed c2532tr_closed
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 23974247277
noncomputable def c2533tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fe0c3f8c032f00c803f2fc03033cc000c3300c3c03000f1
noncomputable def c2533tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03f0cffff0f303fccf03f0c3cf30f33c3fbf0fe03ff8f0f3
noncomputable def c2533t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209150) c2533tl c2533tr
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c2533t⟩
theorem c2533tl_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tl.values = true := by
  decide +kernel
theorem c2533tr_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533tr.values = true := by
  decide +kernel
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 2) c2533t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209150) c2533tl c2533tr (by decide +kernel) c2533tl_closed c2533tr_closed
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part200
