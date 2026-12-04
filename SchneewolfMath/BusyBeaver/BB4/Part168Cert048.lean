import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2748M : Machine 4 := unpackMachine4 22153509217
noncomputable def c2748tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c400f1303c40cf1330c4c331000c00330300c4cf31
noncomputable def c2748tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0dcffc4c00df0034cff130fc433f1ccfc43ff1
noncomputable def c2748tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c2748tlll c2748tllr
noncomputable def c2748tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cdf0334cccdf3337cf0d30c37c30d33c34c0cd
noncomputable def c2748tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc323c0c83c32cf0c83032f0f34cfcdf3f373032
noncomputable def c2748tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c2748tlrl c2748tlrr
noncomputable def c2748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 248845) c2748tll c2748tlr
noncomputable def c2748trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333f23fccb30f2cf3c83f32cccc8f33203ccb3f32
noncomputable def c2748trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ceccc383f0ecfc3b3c0e0c03b300e0f038330e
noncomputable def c2748trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212978) c2748trll c2748trlr
noncomputable def c2748trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc33cf3b3fce3ff38fcce3c3383ccecf33b33ce
noncomputable def c2748trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff0f3ff3cff30ffc0cff303fc30ffcc3fcccff
noncomputable def c2748trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c2748trrl c2748trrr
noncomputable def c2748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2748trl c2748trr
noncomputable def c2748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13106) c2748tl c2748tr
noncomputable def c2748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 5 3 2 0xfcc3300), c2748t⟩
theorem c2748tlll_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748tlll.values = true := by
  decide +kernel
theorem c2748tllr_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748tllr.values = true := by
  decide +kernel
theorem c2748tll_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c2748tlll c2748tllr (by decide +kernel) c2748tlll_closed c2748tllr_closed
theorem c2748tlrl_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748tlrl.values = true := by
  decide +kernel
theorem c2748tlrr_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748tlrr.values = true := by
  decide +kernel
theorem c2748tlr_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c2748tlrl c2748tlrr (by decide +kernel) c2748tlrl_closed c2748tlrr_closed
theorem c2748tl_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 248845) c2748tll c2748tlr (by decide +kernel) c2748tll_closed c2748tlr_closed
theorem c2748trll_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748trll.values = true := by
  decide +kernel
theorem c2748trlr_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748trlr.values = true := by
  decide +kernel
theorem c2748trl_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212978) c2748trll c2748trlr (by decide +kernel) c2748trll_closed c2748trlr_closed
theorem c2748trrl_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748trrl.values = true := by
  decide +kernel
theorem c2748trrr_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748trrr.values = true := by
  decide +kernel
theorem c2748trr_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c2748trrl c2748trrr (by decide +kernel) c2748trrl_closed c2748trrr_closed
theorem c2748tr_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2748trl c2748trr (by decide +kernel) c2748trl_closed c2748trr_closed
theorem c2748t_closed : every (GhostNGram.checkLocal c2748M c2748S 2) c2748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13106) c2748tl c2748tr (by decide +kernel) c2748tl_closed c2748tr_closed
noncomputable def c2748 : VerifiedNonhalting4 := ⟨c2748M,
  GhostNGram.check_neverHalts c2748M c2748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2748t_closed)⟩
noncomputable def c2749M : Machine 4 := unpackMachine4 22793509217
noncomputable def c2749tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30c34cc0df3034c00d03fc43ff1f003403f133cc400f1330c4003000fc0c03130cc433f1
noncomputable def c2749tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c32cc0c8f032f3f37c3cd33f34303200f34cccdf3334c0cd33c37cf0df0334c3cd
noncomputable def c2749tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246541) c2749tll c2749tlr
noncomputable def c2749trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30ce0c0383c0eccfcb30f2cf3cb3ff2cfcc80f320fccb33323f0c833323ccc8ff32
noncomputable def c2749trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff0f3fcc3ff033fcc0ff0c3fcccff033cc3fce3ff3833ce0f338fcce3cf3800ff
noncomputable def c2749tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c2749trl c2749trr
noncomputable def c2749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212018) c2749tl c2749tr
noncomputable def c2749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0x3c3300), c2749t⟩
theorem c2749tll_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749tll.values = true := by
  decide +kernel
theorem c2749tlr_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749tlr.values = true := by
  decide +kernel
theorem c2749tl_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246541) c2749tll c2749tlr (by decide +kernel) c2749tll_closed c2749tlr_closed
theorem c2749trl_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749trl.values = true := by
  decide +kernel
theorem c2749trr_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749trr.values = true := by
  decide +kernel
theorem c2749tr_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c2749trl c2749trr (by decide +kernel) c2749trl_closed c2749trr_closed
theorem c2749t_closed : every (GhostNGram.checkLocal c2749M c2749S 2) c2749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212018) c2749tl c2749tr (by decide +kernel) c2749tl_closed c2749tr_closed
noncomputable def c2749 : VerifiedNonhalting4 := ⟨c2749M,
  GhostNGram.check_neverHalts c2749M c2749S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2749t_closed)⟩
noncomputable def c2750M : Machine 4 := unpackMachine4 21833557217
noncomputable def c2750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc7cf10fc73f103c70f100c3030c0c4cf1
noncomputable def c2750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fff338c0303ffc0ec0f4c323038cce
noncomputable def c2750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2750tl c2750tr
noncomputable def c2750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2750t⟩
theorem c2750tl_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tl.values = true := by
  decide +kernel
theorem c2750tr_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750tr.values = true := by
  decide +kernel
theorem c2750t_closed : every (GhostNGram.checkLocal c2750M c2750S 1) c2750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2750tl c2750tr (by decide +kernel) c2750tl_closed c2750tr_closed
noncomputable def c2750 : VerifiedNonhalting4 := ⟨c2750M,
  GhostNGram.check_neverHalts c2750M c2750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2750t_closed)⟩
noncomputable def c2751M : Machine 4 := unpackMachine4 22473557217
noncomputable def c2751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0f73f13fc7ff103c70f100c3c30c0c43f1
noncomputable def c2751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ff30cfc3f03fcccef3f4c32303bcce
noncomputable def c2751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2751tl c2751tr
noncomputable def c2751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2751t⟩
theorem c2751tl_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tl.values = true := by
  decide +kernel
theorem c2751tr_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751tr.values = true := by
  decide +kernel
theorem c2751t_closed : every (GhostNGram.checkLocal c2751M c2751S 1) c2751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2751tl c2751tr (by decide +kernel) c2751tl_closed c2751tr_closed
noncomputable def c2751 : VerifiedNonhalting4 := ⟨c2751M,
  GhostNGram.check_neverHalts c2751M c2751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2751t_closed)⟩
noncomputable def c2752M : Machine 4 := unpackMachine4 22153589217
noncomputable def c2752tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff1300f4cff1ccfc40ff10ffc40cf130fc4c031000c00f30003c433f1
noncomputable def c2752tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c3c833f2cc0c830f2cc3c80ffd33ff4c3fd303f7c0fdf0ff7cffd
noncomputable def c2752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245821) c2752tll c2752tlr
noncomputable def c2752trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xccf38f3cecc338f0ce0cf38fff20c0383ff23cfc80ff2cffc83f0e
noncomputable def c2752trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffff3fffccffc0fff33ffc03ff30ffc0fc3cff38ffce303fc33ff
noncomputable def c2752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16334) c2752trl c2752trr
noncomputable def c2752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c2752tl c2752tr
noncomputable def c2752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 5 3 2 0xfcc3300), c2752t⟩
theorem c2752tll_closed : every (GhostNGram.checkLocal c2752M c2752S 2) c2752tll.values = true := by
  decide +kernel
theorem c2752tlr_closed : every (GhostNGram.checkLocal c2752M c2752S 2) c2752tlr.values = true := by
  decide +kernel
theorem c2752tl_closed : every (GhostNGram.checkLocal c2752M c2752S 2) c2752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245821) c2752tll c2752tlr (by decide +kernel) c2752tll_closed c2752tlr_closed
theorem c2752trl_closed : every (GhostNGram.checkLocal c2752M c2752S 2) c2752trl.values = true := by
  decide +kernel
theorem c2752trr_closed : every (GhostNGram.checkLocal c2752M c2752S 2) c2752trr.values = true := by
  decide +kernel
theorem c2752tr_closed : every (GhostNGram.checkLocal c2752M c2752S 2) c2752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16334) c2752trl c2752trr (by decide +kernel) c2752trl_closed c2752trr_closed
theorem c2752t_closed : every (GhostNGram.checkLocal c2752M c2752S 2) c2752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c2752tl c2752tr (by decide +kernel) c2752tl_closed c2752tr_closed
noncomputable def c2752 : VerifiedNonhalting4 := ⟨c2752M,
  GhostNGram.check_neverHalts c2752M c2752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2752t_closed)⟩
noncomputable def c2753M : Machine 4 := unpackMachine4 22793589217
noncomputable def c2753tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff73032303f4c3fd03ff433f103fc4c031000c00ff0003c7c03d
noncomputable def c2753tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33ff03ffc3fce03fccc0ff0c038f0ce0cfc80ff20ffc833ce
noncomputable def c2753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c2753tl c2753tr
noncomputable def c2753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2753t⟩
theorem c2753tl_closed : every (GhostNGram.checkLocal c2753M c2753S 2) c2753tl.values = true := by
  decide +kernel
theorem c2753tr_closed : every (GhostNGram.checkLocal c2753M c2753S 2) c2753tr.values = true := by
  decide +kernel
theorem c2753t_closed : every (GhostNGram.checkLocal c2753M c2753S 2) c2753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c2753tl c2753tr (by decide +kernel) c2753tl_closed c2753tr_closed
noncomputable def c2753 : VerifiedNonhalting4 := ⟨c2753M,
  GhostNGram.check_neverHalts c2753M c2753S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2753t_closed)⟩
noncomputable def c2754M : Machine 4 := unpackMachine4 23113445237
noncomputable def c2754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cb03103c70f1c3303cc00c000c03333cc
noncomputable def c2754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ff0f0f3c3cfc8ff23038fc3
noncomputable def c2754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2754tl c2754tr
noncomputable def c2754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2754t⟩
theorem c2754tl_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tl.values = true := by
  decide +kernel
theorem c2754tr_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754tr.values = true := by
  decide +kernel
theorem c2754t_closed : every (GhostNGram.checkLocal c2754M c2754S 1) c2754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2754tl c2754tr (by decide +kernel) c2754tl_closed c2754tr_closed
noncomputable def c2754 : VerifiedNonhalting4 := ⟨c2754M,
  GhostNGram.check_neverHalts c2754M c2754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2754t_closed)⟩
noncomputable def c2755M : Machine 4 := unpackMachine4 23113445297
noncomputable def c2755tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3c80f1c3c4c320f333cc00c00ccc333031
noncomputable def c2755tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcffc03f03ff0ff0f0f3c3cfc8ff23038fc3
noncomputable def c2755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2755tl c2755tr
noncomputable def c2755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2755t⟩
theorem c2755tl_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tl.values = true := by
  decide +kernel
theorem c2755tr_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755tr.values = true := by
  decide +kernel
theorem c2755t_closed : every (GhostNGram.checkLocal c2755M c2755S 1) c2755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2755tl c2755tr (by decide +kernel) c2755tl_closed c2755tr_closed
noncomputable def c2755 : VerifiedNonhalting4 := ⟨c2755M,
  GhostNGram.check_neverHalts c2755M c2755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2755t_closed)⟩
noncomputable def c2756M : Machine 4 := unpackMachine4 23113445357
noncomputable def c2756t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303fc0fff0c0380ff20ffc80fc3cc0c80f31003c40fcc000c003cc300c433f2
noncomputable def c2756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2756t⟩
theorem c2756t_closed : every (GhostNGram.checkLocal c2756M c2756S 2) c2756t.values = true := by
  decide +kernel
noncomputable def c2756 : VerifiedNonhalting4 := ⟨c2756M,
  GhostNGram.check_neverHalts c2756M c2756S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2756t_closed)⟩
noncomputable def c2757M : Machine 4 := unpackMachine4 23113445377
noncomputable def c2757tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf32030cb3c32000c8cf31003c73032300c403cc03f300c0c000c0000c03c30cc31
noncomputable def c2757tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff303fc0cc303f0cccff0f03b3ff20c0380ff20cfcb33f20ffc800c3
noncomputable def c2757t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2757tl c2757tr
noncomputable def c2757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2757t⟩
theorem c2757tl_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757tl.values = true := by
  decide +kernel
theorem c2757tr_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757tr.values = true := by
  decide +kernel
theorem c2757t_closed : every (GhostNGram.checkLocal c2757M c2757S 2) c2757t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2757tl c2757tr (by decide +kernel) c2757tl_closed c2757tr_closed
noncomputable def c2757 : VerifiedNonhalting4 := ⟨c2757M,
  GhostNGram.check_neverHalts c2757M c2757S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2757t_closed)⟩
noncomputable def c2758M : Machine 4 := unpackMachine4 23113445577
noncomputable def c2758tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f1c3c4c320ff33fc00c00fcc3f3031
noncomputable def c2758tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3c33fc8c0e0f0cfc3
noncomputable def c2758t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2758tl c2758tr
noncomputable def c2758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2758t⟩
theorem c2758tl_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tl.values = true := by
  decide +kernel
theorem c2758tr_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758tr.values = true := by
  decide +kernel
theorem c2758t_closed : every (GhostNGram.checkLocal c2758M c2758S 1) c2758t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2758tl c2758tr (by decide +kernel) c2758tl_closed c2758tr_closed
noncomputable def c2758 : VerifiedNonhalting4 := ⟨c2758M,
  GhostNGram.check_neverHalts c2758M c2758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2758t_closed)⟩
noncomputable def c2759M : Machine 4 := unpackMachine4 23113445597
noncomputable def c2759tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc80f1c3c4c320ff33fc00c00fcc3f3031
noncomputable def c2759tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff03ff0ff0fff3c33fc8c0e0f0cfc3
noncomputable def c2759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2759tl c2759tr
noncomputable def c2759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2759t⟩
theorem c2759tl_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tl.values = true := by
  decide +kernel
theorem c2759tr_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759tr.values = true := by
  decide +kernel
theorem c2759t_closed : every (GhostNGram.checkLocal c2759M c2759S 1) c2759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2759tl c2759tr (by decide +kernel) c2759tl_closed c2759tr_closed
noncomputable def c2759 : VerifiedNonhalting4 := ⟨c2759M,
  GhostNGram.check_neverHalts c2759M c2759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2759t_closed)⟩
noncomputable def c2760M : Machine 4 := unpackMachine4 23177493217
noncomputable def c2760tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf31330c4c331cfcc00f300fcc0c0310ccc33c3000cc33030000c030300f0c33330
noncomputable def c2760tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc3cd3333403cd30334cf0d003340ccd33034cff130034ccf1303c40cf130fc4c30d
noncomputable def c2760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2760tll c2760tlr
noncomputable def c2760trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0e0c03b300e0ffcb33f203fcb3ff2cf3cb3f32cc3cb3c3233f373032cccc833f2
noncomputable def c2760trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff333fc0fc3303fcc3ffccf3b30cecf3383f0e0cc3b330ecfc3b3fce
noncomputable def c2760tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211982) c2760trl c2760trr
noncomputable def c2760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c2760tl c2760tr
noncomputable def c2760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2760t⟩
theorem c2760tll_closed : every (GhostNGram.checkLocal c2760M c2760S 2) c2760tll.values = true := by
  decide +kernel
theorem c2760tlr_closed : every (GhostNGram.checkLocal c2760M c2760S 2) c2760tlr.values = true := by
  decide +kernel
theorem c2760tl_closed : every (GhostNGram.checkLocal c2760M c2760S 2) c2760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2760tll c2760tlr (by decide +kernel) c2760tll_closed c2760tlr_closed
theorem c2760trl_closed : every (GhostNGram.checkLocal c2760M c2760S 2) c2760trl.values = true := by
  decide +kernel
theorem c2760trr_closed : every (GhostNGram.checkLocal c2760M c2760S 2) c2760trr.values = true := by
  decide +kernel
theorem c2760tr_closed : every (GhostNGram.checkLocal c2760M c2760S 2) c2760tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211982) c2760trl c2760trr (by decide +kernel) c2760trl_closed c2760trr_closed
theorem c2760t_closed : every (GhostNGram.checkLocal c2760M c2760S 2) c2760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c2760tl c2760tr (by decide +kernel) c2760tl_closed c2760tr_closed
noncomputable def c2760 : VerifiedNonhalting4 := ⟨c2760M,
  GhostNGram.check_neverHalts c2760M c2760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2760t_closed)⟩
noncomputable def c2761M : Machine 4 := unpackMachine4 23177573217
noncomputable def c2761tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff40ff1303f403fd0ffc0c031000c033f003fc000f1
noncomputable def c2761tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ffc3fce03f0cc0ff03fc8300e33ff730320cfc833ce
noncomputable def c2761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2761tl c2761tr
noncomputable def c2761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2761t⟩
theorem c2761tl_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761tl.values = true := by
  decide +kernel
theorem c2761tr_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761tr.values = true := by
  decide +kernel
theorem c2761t_closed : every (GhostNGram.checkLocal c2761M c2761S 2) c2761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2761tl c2761tr (by decide +kernel) c2761tl_closed c2761tr_closed
noncomputable def c2761 : VerifiedNonhalting4 := ⟨c2761M,
  GhostNGram.check_neverHalts c2761M c2761S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2761t_closed)⟩
noncomputable def c2762M : Machine 4 := unpackMachine4 23241493217
noncomputable def c2762tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c4c33133cc4c0310fcc33f30330c7333000cc033300f0c000300c0c33030cf0c00f30
noncomputable def c2762tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd00f34c3cd0333400cd30334cccd30c34c00d33034c3f1033c4ccf133fc4cf0d
noncomputable def c2762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2762tll c2762tlr
noncomputable def c2762trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c0ecc0383c0ecffc80ff20ffc8300e0cfcb30f2cf3cb3332cc0cb3c32cfccb33f2
noncomputable def c2762trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0fff303ff3fce03f0cccffccf3b3cce00f3b3f0eccc383f0ecc3380fce
noncomputable def c2762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c2762trl c2762trr
noncomputable def c2762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2762tl c2762tr
noncomputable def c2762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2762t⟩
theorem c2762tll_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tll.values = true := by
  decide +kernel
theorem c2762tlr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tlr.values = true := by
  decide +kernel
theorem c2762tl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2762tll c2762tlr (by decide +kernel) c2762tll_closed c2762tlr_closed
theorem c2762trl_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trl.values = true := by
  decide +kernel
theorem c2762trr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762trr.values = true := by
  decide +kernel
theorem c2762tr_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c2762trl c2762trr (by decide +kernel) c2762trl_closed c2762trr_closed
theorem c2762t_closed : every (GhostNGram.checkLocal c2762M c2762S 2) c2762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2762tl c2762tr (by decide +kernel) c2762tl_closed c2762tr_closed
noncomputable def c2762 : VerifiedNonhalting4 := ⟨c2762M,
  GhostNGram.check_neverHalts c2762M c2762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2762t_closed)⟩
noncomputable def c2763M : Machine 4 := unpackMachine4 23241573217
noncomputable def c2763tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff4c3fd03fc400fd303f43ff0300c433f0000c003f003fc000f1
noncomputable def c2763tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303fc0fff03f383fce03f0c300e00f3833f233ff7303203fc833ce
noncomputable def c2763t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2763tl c2763tr
noncomputable def c2763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2763t⟩
theorem c2763tl_closed : every (GhostNGram.checkLocal c2763M c2763S 2) c2763tl.values = true := by
  decide +kernel
theorem c2763tr_closed : every (GhostNGram.checkLocal c2763M c2763S 2) c2763tr.values = true := by
  decide +kernel
theorem c2763t_closed : every (GhostNGram.checkLocal c2763M c2763S 2) c2763t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2763tl c2763tr (by decide +kernel) c2763tl_closed c2763tr_closed
noncomputable def c2763 : VerifiedNonhalting4 := ⟨c2763M,
  GhostNGram.check_neverHalts c2763M c2763S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2763t_closed)⟩
noncomputable def c2764M : Machine 4 := unpackMachine4 23305445217
noncomputable def c2764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcfff0ff0ffcfc30f0f3c303fcff20fcb3f2c3c4030c0c40f130c8c0e
noncomputable def c2764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2764t⟩
theorem c2764t_closed : every (GhostNGram.checkLocal c2764M c2764S 1) c2764t.values = true := by
  decide +kernel
noncomputable def c2764 : VerifiedNonhalting4 := ⟨c2764M,
  GhostNGram.check_neverHalts c2764M c2764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2764t_closed)⟩
noncomputable def c2765M : Machine 4 := unpackMachine4 23433461217
noncomputable def c2765tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x91a9000006876372400001a1d0000000031405a91a00000501724680000140400001c80c50154c8d15d87dc0e2a345761f7014c8d15d87dc246a4457613680000000000c000000447203008dc9115d84da0014c00000501
noncomputable def c2765tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x28e29761f3a34c38a5d87ce8d54c3915d829f4e28e45760a7d14c3915d829f6372400745a856953074578d84a38a1d15e36130e2874578d84c8dc0001e4457246800079114a8dc0001e4453237074619115c54c1d15e361
noncomputable def c2765tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1428161684257) c2765tll c2765tlr
noncomputable def c2765trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 14 0x1401d184ca469545760c4e0001511c830380000461447020001400003038532346145c1e14c1400001c08a8dc5d84d5913237176135645a91a5d84d59169531761f3a35c54c5d87ce8d7246976135646468500000702
noncomputable def c2765trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 13 0xa8dc1d15d893323707457624da91a1d15d893724680007445c00001d185117724687457624c00008511c803005300007445e46a40074576a38a8c01d17179532300745c5e8dc9001d15da9a91a0001d117
noncomputable def c2765tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 623514452626510) c2765trl c2765trr
noncomputable def c2765t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1427498323597) c2765tl c2765tr
noncomputable def c2765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x74614576074574614401d14472214470001c0000), (unpackWindows 21 3 6 0x2372491a91532314c8ce2a332370a8dc72469a91a8dc56469554c38530e38a39c54c69530014c30e28a38a000140000), c2765t⟩
theorem c2765tll_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765tll.values = true := by
  decide +kernel
theorem c2765tlr_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765tlr.values = true := by
  decide +kernel
theorem c2765tl_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1428161684257) c2765tll c2765tlr (by decide +kernel) c2765tll_closed c2765tlr_closed
theorem c2765trl_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765trl.values = true := by
  decide +kernel
theorem c2765trr_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765trr.values = true := by
  decide +kernel
theorem c2765tr_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 623514452626510) c2765trl c2765trr (by decide +kernel) c2765trl_closed c2765trr_closed
theorem c2765t_closed : every (GhostNGram.checkLocal c2765M c2765S 2) c2765t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1427498323597) c2765tl c2765tr (by decide +kernel) c2765tl_closed c2765tr_closed
noncomputable def c2765 : VerifiedNonhalting4 := ⟨c2765M,
  GhostNGram.check_neverHalts c2765M c2765S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2765t_closed)⟩
noncomputable def c2766M : Machine 4 := unpackMachine4 23433469217
noncomputable def c2766tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x32810000740ca0794e3f32bd001540000a069ca000028162b6fccaf422adbf32bd0000000006000003ce81802ab6fccaf4374e3f32bd0
noncomputable def c2766tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x29ca66578f12a8a0000e094c5665766da455995d9b55ba66578f1531477e77269151df9dc956e8001f8f69ca0007e3d56e877e78f4055665766d
noncomputable def c2766tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22923869601) c2766tll c2766tlr
noncomputable def c2766trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaa63f3255e6298fcc957800280efcaadd3803bf34b94e00efcd2dd38000287b94e0000a1e0000fcbce08002800050e000af3a1438aadbf2fa1e
noncomputable def c2766trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x15ba1df9973a72877e65cc0550007797a728001de5c0001df97978ab603be99b74e00efa66dd22fcc957b948bf3255e62b603be99800065e7403
noncomputable def c2766tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2381088761182) c2766trl c2766trr
noncomputable def c2766t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3934861132674) c2766tl c2766tr
noncomputable def c2766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x3bf2fcc9f9780ef79d1979c0038000), (unpackWindows 17 3 5 0x729cdd39156d8ad955ba728add3948ee918a98c530aa6522a531402a80028000), c2766t⟩
theorem c2766tll_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766tll.values = true := by
  decide +kernel
theorem c2766tlr_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766tlr.values = true := by
  decide +kernel
theorem c2766tl_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22923869601) c2766tll c2766tlr (by decide +kernel) c2766tll_closed c2766tlr_closed
theorem c2766trl_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766trl.values = true := by
  decide +kernel
theorem c2766trr_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766trr.values = true := by
  decide +kernel
theorem c2766tr_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2381088761182) c2766trl c2766trr (by decide +kernel) c2766trl_closed c2766trr_closed
theorem c2766t_closed : every (GhostNGram.checkLocal c2766M c2766S 2) c2766t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3934861132674) c2766tl c2766tr (by decide +kernel) c2766tl_closed c2766tr_closed
noncomputable def c2766 : VerifiedNonhalting4 := ⟨c2766M,
  GhostNGram.check_neverHalts c2766M c2766S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2766t_closed)⟩
noncomputable def c2767M : Machine 4 := unpackMachine4 23433493217
noncomputable def c2767tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf31330c4c331cfcc00f300fcc0c0310ccc33c3000cc33030000c030300f0c33330
noncomputable def c2767tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x33334c3cd30334cf0d003340ccd33034cff130034ccf1303c40cf130fc4c30d
noncomputable def c2767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2767tll c2767tlr
noncomputable def c2767trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0383c0ecffc80ff20ffc8300e0cfcb30f2cf3cb3332cc0cb3c32cfccb33f2
noncomputable def c2767trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff333fc0fc3303fcc3ffccf3b30cecf3383f0e0cc3b330ecfc3b3fce
noncomputable def c2767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211982) c2767trl c2767trr
noncomputable def c2767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2767tl c2767tr
noncomputable def c2767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2767t⟩
theorem c2767tll_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tll.values = true := by
  decide +kernel
theorem c2767tlr_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tlr.values = true := by
  decide +kernel
theorem c2767tl_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2767tll c2767tlr (by decide +kernel) c2767tll_closed c2767tlr_closed
theorem c2767trl_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767trl.values = true := by
  decide +kernel
theorem c2767trr_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767trr.values = true := by
  decide +kernel
theorem c2767tr_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211982) c2767trl c2767trr (by decide +kernel) c2767trl_closed c2767trr_closed
theorem c2767t_closed : every (GhostNGram.checkLocal c2767M c2767S 2) c2767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2767tl c2767tr (by decide +kernel) c2767tl_closed c2767tr_closed
noncomputable def c2767 : VerifiedNonhalting4 := ⟨c2767M,
  GhostNGram.check_neverHalts c2767M c2767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2767t_closed)⟩
noncomputable def c2768M : Machine 4 := unpackMachine4 23433501217
noncomputable def c2768tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1cfcc400f133cc7333103cc43f3130cc7303100cc4c031000c00f300c0c43331
noncomputable def c2768tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0c830f233f340fcdc3f373032c0f34c0cd00f3400cd33fc4c00dc0334c3cd
noncomputable def c2768tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c2768tll c2768tlr
noncomputable def c2768trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f3b33cecc338300e0fc3803cecffc80ff20ffcb33f23c3c833f23cfc8fff2
noncomputable def c2768trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff3fff03ffc33ffccffccfff00ffc30ffcc3fc0fc333f3b3fce303fcc3ff
noncomputable def c2768tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4046) c2768trl c2768trr
noncomputable def c2768t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2768tl c2768tr
noncomputable def c2768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c2768t⟩
theorem c2768tll_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tll.values = true := by
  decide +kernel
theorem c2768tlr_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tlr.values = true := by
  decide +kernel
theorem c2768tl_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c2768tll c2768tlr (by decide +kernel) c2768tll_closed c2768tlr_closed
theorem c2768trl_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768trl.values = true := by
  decide +kernel
theorem c2768trr_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768trr.values = true := by
  decide +kernel
theorem c2768tr_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4046) c2768trl c2768trr (by decide +kernel) c2768trl_closed c2768trr_closed
theorem c2768t_closed : every (GhostNGram.checkLocal c2768M c2768S 2) c2768t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2768tl c2768tr (by decide +kernel) c2768tl_closed c2768tr_closed
noncomputable def c2768 : VerifiedNonhalting4 := ⟨c2768M,
  GhostNGram.check_neverHalts c2768M c2768S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2768t_closed)⟩
noncomputable def c2769M : Machine 4 := unpackMachine4 23433509217
noncomputable def c2769tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30034cc0d30fc40cf1333c4cff1003c4c33133cc4c031000c00f30330c4c0f1
noncomputable def c2769tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f32cfcc833320f0cb3c32cccc8cfcd0c0c8cccd33c34c0cd30f373032
noncomputable def c2769tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c2769tll c2769tlr
noncomputable def c2769trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330eccc383c0e0c03b300ecf0380ff20ffc833f2cf3c803f2ccfcb3ff2
noncomputable def c2769trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffcccff303fc0cff30fff3fce03f0f3ccecfc3b30ceccf3800ff
noncomputable def c2769tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c2769trl c2769trr
noncomputable def c2769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2769tl c2769tr
noncomputable def c2769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2769t⟩
theorem c2769tll_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769tll.values = true := by
  decide +kernel
theorem c2769tlr_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769tlr.values = true := by
  decide +kernel
theorem c2769tl_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c2769tll c2769tlr (by decide +kernel) c2769tll_closed c2769tlr_closed
theorem c2769trl_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769trl.values = true := by
  decide +kernel
theorem c2769trr_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769trr.values = true := by
  decide +kernel
theorem c2769tr_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c2769trl c2769trr (by decide +kernel) c2769trl_closed c2769trr_closed
theorem c2769t_closed : every (GhostNGram.checkLocal c2769M c2769S 2) c2769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2769tl c2769tr (by decide +kernel) c2769tl_closed c2769tr_closed
noncomputable def c2769 : VerifiedNonhalting4 := ⟨c2769M,
  GhostNGram.check_neverHalts c2769M c2769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2769t_closed)⟩
noncomputable def c2770M : Machine 4 := unpackMachine4 23433541217
noncomputable def c2770tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xbcb203b63565988007cb555e476d72d63970007cb50155569ee85d970007cb5965c001f2d72ec800089d0000000ca040001d0328176620000a0400000001800000d3a060005500002818e620000a0731c800089d
noncomputable def c2770tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1db56978e62001da5e59880076970154001da5ef2c80ed7460001569d00dd988007697cbb203b5d18aabb6ad91e000a03b6aa8002800050ecc4a0000e0800036ad382000ad3a143b31c80ed746
noncomputable def c2770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 730815529858) c2770tl c2770tr
noncomputable def c2770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x76d5b5680ed69d1569c0038000), (unpackWindows 14 3 5 0x2f2ce639cbb2555d5794b318e62ecc6597472e765c02a80028000), c2770t⟩
theorem c2770tl_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770tl.values = true := by
  decide +kernel
theorem c2770tr_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770tr.values = true := by
  decide +kernel
theorem c2770t_closed : every (GhostNGram.checkLocal c2770M c2770S 2) c2770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 730815529858) c2770tl c2770tr (by decide +kernel) c2770tl_closed c2770tr_closed
noncomputable def c2770 : VerifiedNonhalting4 := ⟨c2770M,
  GhostNGram.check_neverHalts c2770M c2770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2770t_closed)⟩
noncomputable def c2771M : Machine 4 := unpackMachine4 23433549217
noncomputable def c2771tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330320cfc8c3fd300f4c0fd33ff40cf130fc4c031000c00f30003c4cff1
noncomputable def c2771tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff33ffc0fc3ccf3b3fce303ff300e0fc3b3ff203fc83ff20c03b30ce
noncomputable def c2771t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c2771tl c2771tr
noncomputable def c2771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c2771t⟩
theorem c2771tl_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tl.values = true := by
  decide +kernel
theorem c2771tr_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771tr.values = true := by
  decide +kernel
theorem c2771t_closed : every (GhostNGram.checkLocal c2771M c2771S 2) c2771t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c2771tl c2771tr (by decide +kernel) c2771tl_closed c2771tr_closed
noncomputable def c2771 : VerifiedNonhalting4 := ⟨c2771M,
  GhostNGram.check_neverHalts c2771M c2771S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2771t_closed)⟩
noncomputable def c2772M : Machine 4 := unpackMachine4 23433573217
noncomputable def c2772tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff0ccfc00ff00ffc330f0000c00f300c3c033f0
noncomputable def c2772tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fd300f4c0fd00ff40ff1003c40cf130fc4cff1
noncomputable def c2772tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2772tll c2772tlr
noncomputable def c2772trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0e0ffcb3ff20c03b33f233ff730320cfc80ff2
noncomputable def c2772trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ffcc0ff03fff3fce0cf3b33ce0ff380fc3
noncomputable def c2772tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c2772trl c2772trr
noncomputable def c2772t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2772tl c2772tr
noncomputable def c2772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c2772t⟩
theorem c2772tll_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tll.values = true := by
  decide +kernel
theorem c2772tlr_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tlr.values = true := by
  decide +kernel
theorem c2772tl_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2772tll c2772tlr (by decide +kernel) c2772tll_closed c2772tlr_closed
theorem c2772trl_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772trl.values = true := by
  decide +kernel
theorem c2772trr_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772trr.values = true := by
  decide +kernel
theorem c2772tr_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c2772trl c2772trr (by decide +kernel) c2772trl_closed c2772trr_closed
theorem c2772t_closed : every (GhostNGram.checkLocal c2772M c2772S 2) c2772t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2772tl c2772tr (by decide +kernel) c2772tl_closed c2772tr_closed
noncomputable def c2772 : VerifiedNonhalting4 := ⟨c2772M,
  GhostNGram.check_neverHalts c2772M c2772S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2772t_closed)⟩
noncomputable def c2773M : Machine 4 := unpackMachine4 23433581217
noncomputable def c2773tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0f10c3c730f13c3c7c031000c00f30300c400f1
noncomputable def c2773tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc40ff133fc4f3f130fc433f1ccfc7f3f1
noncomputable def c2773tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c2773tlll c2773tllr
noncomputable def c2773tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff4c0fdf03f4c03dcffc4fff1fffc7c03d
noncomputable def c2773tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfcbcffdcc0cb0ffd30ff7c3fd03ff4cffd
noncomputable def c2773tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197629) c2773tlrl c2773tlrr
noncomputable def c2773tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c2773tll c2773tlr
noncomputable def c2773trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038fff2fffc83ff23cfcbf3f203fcb3ff2
noncomputable def c2773trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3cf3833ceccf38f0cefc0383f0ecc33bf0ce
noncomputable def c2773trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c2773trll c2773trlr
noncomputable def c2773trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f0cffcefff383fce03f38cfcef3f3b3fce
noncomputable def c2773trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfffff3fff3ffffcffff03fc0fff33ffc3fff
noncomputable def c2773trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49407) c2773trrl c2773trrr
noncomputable def c2773tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259022) c2773trl c2773trr
noncomputable def c2773t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c2773tl c2773tr
noncomputable def c2773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 7 3 2 0x3f3f30fc300), c2773t⟩
theorem c2773tlll_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tlll.values = true := by
  decide +kernel
theorem c2773tllr_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tllr.values = true := by
  decide +kernel
theorem c2773tll_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c2773tlll c2773tllr (by decide +kernel) c2773tlll_closed c2773tllr_closed
theorem c2773tlrl_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tlrl.values = true := by
  decide +kernel
theorem c2773tlrr_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tlrr.values = true := by
  decide +kernel
theorem c2773tlr_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197629) c2773tlrl c2773tlrr (by decide +kernel) c2773tlrl_closed c2773tlrr_closed
theorem c2773tl_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c2773tll c2773tlr (by decide +kernel) c2773tll_closed c2773tlr_closed
theorem c2773trll_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773trll.values = true := by
  decide +kernel
theorem c2773trlr_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773trlr.values = true := by
  decide +kernel
theorem c2773trl_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c2773trll c2773trlr (by decide +kernel) c2773trll_closed c2773trlr_closed
theorem c2773trrl_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773trrl.values = true := by
  decide +kernel
theorem c2773trrr_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773trrr.values = true := by
  decide +kernel
theorem c2773trr_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49407) c2773trrl c2773trrr (by decide +kernel) c2773trrl_closed c2773trrr_closed
theorem c2773tr_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259022) c2773trl c2773trr (by decide +kernel) c2773trl_closed c2773trr_closed
theorem c2773t_closed : every (GhostNGram.checkLocal c2773M c2773S 2) c2773t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c2773tl c2773tr (by decide +kernel) c2773tl_closed c2773tr_closed
noncomputable def c2773 : VerifiedNonhalting4 := ⟨c2773M,
  GhostNGram.check_neverHalts c2773M c2773S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2773t_closed)⟩
noncomputable def c2774M : Machine 4 := unpackMachine4 23433589217
noncomputable def c2774tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f20c3cb30f233ff4c0fd30ff7303233fc40cf130fc4c031000c00f30003c4c03d
noncomputable def c2774tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff00ffc0fc3303fcc3ffccf383f0ecc33b3ff203fc83ff20c03b3fce
noncomputable def c2774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c2774tl c2774tr
noncomputable def c2774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c2774t⟩
theorem c2774tl_closed : every (GhostNGram.checkLocal c2774M c2774S 2) c2774tl.values = true := by
  decide +kernel
theorem c2774tr_closed : every (GhostNGram.checkLocal c2774M c2774S 2) c2774tr.values = true := by
  decide +kernel
theorem c2774t_closed : every (GhostNGram.checkLocal c2774M c2774S 2) c2774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c2774tl c2774tr (by decide +kernel) c2774tl_closed c2774tr_closed
noncomputable def c2774 : VerifiedNonhalting4 := ⟨c2774M,
  GhostNGram.check_neverHalts c2774M c2774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2774t_closed)⟩
noncomputable def c2775M : Machine 4 := unpackMachine4 23497445217
noncomputable def c2775t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303fc0fff0ffc8300e03f0f30320cfc80f31000c0c031003c40ff2
noncomputable def c2775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2775t⟩
theorem c2775t_closed : every (GhostNGram.checkLocal c2775M c2775S 2) c2775t.values = true := by
  decide +kernel
noncomputable def c2775 : VerifiedNonhalting4 := ⟨c2775M,
  GhostNGram.check_neverHalts c2775M c2775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2775t_closed)⟩
noncomputable def c2776M : Machine 4 := unpackMachine4 23561445217
noncomputable def c2776t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0ff03ffc0cc303fc8300e03f0c033203cc800f1000c0c031cc0c833f2
noncomputable def c2776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2776t⟩
theorem c2776t_closed : every (GhostNGram.checkLocal c2776M c2776S 2) c2776t.values = true := by
  decide +kernel
noncomputable def c2776 : VerifiedNonhalting4 := ⟨c2776M,
  GhostNGram.check_neverHalts c2776M c2776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2776t_closed)⟩
noncomputable def c2777M : Machine 4 := unpackMachine4 23625445217
noncomputable def c2777tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333f203fcb3c32cfcc833f233cc400f1000c0c031330c73032
noncomputable def c2777tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffc0fc3303fcccff0000c0c03cffc8300e0f0380f03
noncomputable def c2777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c2777tl c2777tr
noncomputable def c2777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2777t⟩
theorem c2777tl_closed : every (GhostNGram.checkLocal c2777M c2777S 2) c2777tl.values = true := by
  decide +kernel
theorem c2777tr_closed : every (GhostNGram.checkLocal c2777M c2777S 2) c2777tr.values = true := by
  decide +kernel
theorem c2777t_closed : every (GhostNGram.checkLocal c2777M c2777S 2) c2777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c2777tl c2777tr (by decide +kernel) c2777tl_closed c2777tr_closed
noncomputable def c2777 : VerifiedNonhalting4 := ⟨c2777M,
  GhostNGram.check_neverHalts c2777M c2777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2777t_closed)⟩
noncomputable def c2778M : Machine 4 := unpackMachine4 23753445237
noncomputable def c2778tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x26879df13131a1e77c4cc4633bce8f2988cef3a3ca628001f130098cef3a3c4c633bce8f314c0000a1c0000000060298a000018000133bce872318cef3a3c
noncomputable def c2778tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x6a8a0000e080004ef33828d30000db4714c00036d12a8a0000e0b0d500002810000000ca0634c00f3a5cc46879df13134c00f3a5c01540000a0534c00036d1
noncomputable def c2778tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2412192955468) c2778tll c2778tlr
noncomputable def c2778trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xc354001e65c0001e77997a6293bcdf880005e674830154001e65d31a4ef37e28c693bcdf8a98680f3baaa61a000143800280f3baa02693bcdf8b11a4ef37e2
noncomputable def c2778trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x234c5e6f8d3c53179be34f118de6f8d3a62379be34d34c5e6f8d3026379be34d318de6f8d38d3079de6df14c1e779b7001379be34e318de6f8d3
noncomputable def c2778tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1326103099831) c2778trl c2778trr
noncomputable def c2778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671089934) c2778tl c2778tr
noncomputable def c2778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1e779de603cc0038000), (unpackWindows 19 3 5 0x18a6234c2698a62988d231a263402694c47118c6314c6204c6986e1aa015400240028000), c2778t⟩
theorem c2778tll_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tll.values = true := by
  decide +kernel
theorem c2778tlr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tlr.values = true := by
  decide +kernel
theorem c2778tl_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2412192955468) c2778tll c2778tlr (by decide +kernel) c2778tll_closed c2778tlr_closed
theorem c2778trl_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trl.values = true := by
  decide +kernel
theorem c2778trr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778trr.values = true := by
  decide +kernel
theorem c2778tr_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1326103099831) c2778trl c2778trr (by decide +kernel) c2778trl_closed c2778trr_closed
theorem c2778t_closed : every (GhostNGram.checkLocal c2778M c2778S 2) c2778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671089934) c2778tl c2778tr (by decide +kernel) c2778tl_closed c2778tr_closed
noncomputable def c2778 : VerifiedNonhalting4 := ⟨c2778M,
  GhostNGram.check_neverHalts c2778M c2778S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2778t_closed)⟩
noncomputable def c2779M : Machine 4 := unpackMachine4 23753445297
noncomputable def c2779t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcfff30ffc0fff03fcc3ff20c038c0ff0cfc800f1cc0c83fcc000c033cc300c40ff2
noncomputable def c2779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2779t⟩
theorem c2779t_closed : every (GhostNGram.checkLocal c2779M c2779S 2) c2779t.values = true := by
  decide +kernel
noncomputable def c2779 : VerifiedNonhalting4 := ⟨c2779M,
  GhostNGram.check_neverHalts c2779M c2779S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2779t_closed)⟩
noncomputable def c2780M : Machine 4 := unpackMachine4 23753445337
noncomputable def c2780tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0cb3f3233cc400f1cc0c83fcc300c40f0c000c00c300cf30cc31
noncomputable def c2780tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff33ffc0ff3303fcccffcffc8300eccfc80ff20ffc83c0e
noncomputable def c2780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2780tl c2780tr
noncomputable def c2780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c2780t⟩
theorem c2780tl_closed : every (GhostNGram.checkLocal c2780M c2780S 2) c2780tl.values = true := by
  decide +kernel
theorem c2780tr_closed : every (GhostNGram.checkLocal c2780M c2780S 2) c2780tr.values = true := by
  decide +kernel
theorem c2780t_closed : every (GhostNGram.checkLocal c2780M c2780S 2) c2780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2780tl c2780tr (by decide +kernel) c2780tl_closed c2780tr_closed
noncomputable def c2780 : VerifiedNonhalting4 := ⟨c2780M,
  GhostNGram.check_neverHalts c2780M c2780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2780t_closed)⟩
noncomputable def c2781M : Machine 4 := unpackMachine4 23753445397
noncomputable def c2781tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf2300c400f1cc0c833cc000c030cc0f3303fcc
noncomputable def c2781tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc0f3f303fc0ff303fc8300e00fcc033f
noncomputable def c2781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2781tl c2781tr
noncomputable def c2781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c2781t⟩
theorem c2781tl_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tl.values = true := by
  decide +kernel
theorem c2781tr_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781tr.values = true := by
  decide +kernel
theorem c2781t_closed : every (GhostNGram.checkLocal c2781M c2781S 2) c2781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2781tl c2781tr (by decide +kernel) c2781tl_closed c2781tr_closed
noncomputable def c2781 : VerifiedNonhalting4 := ⟨c2781M,
  GhostNGram.check_neverHalts c2781M c2781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2781t_closed)⟩
noncomputable def c2782M : Machine 4 := unpackMachine4 23753445597
noncomputable def c2782t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303fc0fff03fc8300e03fcc00f1cc0c83ffc000c033fc300c433f2
noncomputable def c2782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2782t⟩
theorem c2782t_closed : every (GhostNGram.checkLocal c2782M c2782S 2) c2782t.values = true := by
  decide +kernel
noncomputable def c2782 : VerifiedNonhalting4 := ⟨c2782M,
  GhostNGram.check_neverHalts c2782M c2782S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2782t_closed)⟩
noncomputable def c2783M : Machine 4 := unpackMachine4 23881493217
noncomputable def c2783tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf130cc4cf31300c43f30cfcc0cc310ccc33c3000cc33030000c030300f0c33330
noncomputable def c2783tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30f34cfcd0333400cd30334cccd30c34c00d33034c3f1033c4ccf133fc4cf0d
noncomputable def c2783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2783tll c2783tlr
noncomputable def c2783trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330e0f03b3c0e0c0383ff2cffcb300eccfcb3cf20cfcb3f32cf0cb3332cc3c80ff2
noncomputable def c2783trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffccfff333fc0ff3303fcc3ff0ff3833ceccf3b30ce0fc3b3f0ecf33b3fce
noncomputable def c2783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c2783trl c2783trr
noncomputable def c2783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2783tl c2783tr
noncomputable def c2783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2783t⟩
theorem c2783tll_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783tll.values = true := by
  decide +kernel
theorem c2783tlr_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783tlr.values = true := by
  decide +kernel
theorem c2783tl_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2783tll c2783tlr (by decide +kernel) c2783tll_closed c2783tlr_closed
theorem c2783trl_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783trl.values = true := by
  decide +kernel
theorem c2783trr_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783trr.values = true := by
  decide +kernel
theorem c2783tr_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c2783trl c2783trr (by decide +kernel) c2783trl_closed c2783trr_closed
theorem c2783t_closed : every (GhostNGram.checkLocal c2783M c2783S 2) c2783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2783tl c2783tr (by decide +kernel) c2783tl_closed c2783tr_closed
noncomputable def c2783 : VerifiedNonhalting4 := ⟨c2783M,
  GhostNGram.check_neverHalts c2783M c2783S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2783t_closed)⟩
noncomputable def c2784M : Machine 4 := unpackMachine4 23881573217
noncomputable def c2784tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ff40ff1303f4c3fd0ffc0c031000c033f003fc000f1
noncomputable def c2784tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0ff380ff3303fc300ecc0c833f203fc833ce
noncomputable def c2784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2784tl c2784tr
noncomputable def c2784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2784t⟩
theorem c2784tl_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784tl.values = true := by
  decide +kernel
theorem c2784tr_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784tr.values = true := by
  decide +kernel
theorem c2784t_closed : every (GhostNGram.checkLocal c2784M c2784S 2) c2784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2784tl c2784tr (by decide +kernel) c2784tl_closed c2784tr_closed
noncomputable def c2784 : VerifiedNonhalting4 := ⟨c2784M,
  GhostNGram.check_neverHalts c2784M c2784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2784t_closed)⟩
noncomputable def c2785M : Machine 4 := unpackMachine4 23945493217
noncomputable def c2785tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c4c33133cc4c0310fcc33f30330c7333000cc033300f0c000300c0c33030cf0c00f30
noncomputable def c2785tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfcd00f34c3cd0333400cd30334cccd30c34c00d33034c3f1033c4ccf133fc4cf0d
noncomputable def c2785tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2785tll c2785tlr
noncomputable def c2785trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc383c0ecf038300e0ffcb3ff2cc03b33f2cf3c833f2cfccb3032cf0cb3332cc3c80ff2
noncomputable def c2785trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fff03ffccfff30ffcc0ff333fc33ffcff3b33ce03f3b30ce0fc3b3f0ecf3380ff3
noncomputable def c2785tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209678) c2785trl c2785trr
noncomputable def c2785t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53197) c2785tl c2785tr
noncomputable def c2785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c2785t⟩
theorem c2785tll_closed : every (GhostNGram.checkLocal c2785M c2785S 2) c2785tll.values = true := by
  decide +kernel
theorem c2785tlr_closed : every (GhostNGram.checkLocal c2785M c2785S 2) c2785tlr.values = true := by
  decide +kernel
theorem c2785tl_closed : every (GhostNGram.checkLocal c2785M c2785S 2) c2785tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2785tll c2785tlr (by decide +kernel) c2785tll_closed c2785tlr_closed
theorem c2785trl_closed : every (GhostNGram.checkLocal c2785M c2785S 2) c2785trl.values = true := by
  decide +kernel
theorem c2785trr_closed : every (GhostNGram.checkLocal c2785M c2785S 2) c2785trr.values = true := by
  decide +kernel
theorem c2785tr_closed : every (GhostNGram.checkLocal c2785M c2785S 2) c2785tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209678) c2785trl c2785trr (by decide +kernel) c2785trl_closed c2785trr_closed
theorem c2785t_closed : every (GhostNGram.checkLocal c2785M c2785S 2) c2785t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53197) c2785tl c2785tr (by decide +kernel) c2785tl_closed c2785tr_closed
noncomputable def c2785 : VerifiedNonhalting4 := ⟨c2785M,
  GhostNGram.check_neverHalts c2785M c2785S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2785t_closed)⟩
noncomputable def c2786M : Machine 4 := unpackMachine4 23945573217
noncomputable def c2786tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff4cffd303f403fd30ff4c031003c40ff0000c033f00ffc00ff1
noncomputable def c2786tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc0ff3303fc33ff0cf380fce0cfc80ff20c0383fce
noncomputable def c2786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2786tl c2786tr
noncomputable def c2786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2786t⟩
theorem c2786tl_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786tl.values = true := by
  decide +kernel
theorem c2786tr_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786tr.values = true := by
  decide +kernel
theorem c2786t_closed : every (GhostNGram.checkLocal c2786M c2786S 2) c2786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2786tl c2786tr (by decide +kernel) c2786tl_closed c2786tr_closed
noncomputable def c2786 : VerifiedNonhalting4 := ⟨c2786M,
  GhostNGram.check_neverHalts c2786M c2786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2786t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
