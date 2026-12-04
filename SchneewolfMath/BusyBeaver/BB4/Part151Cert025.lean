import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def c2530M : Machine 4 := unpackMachine4 2574868677
noncomputable def c2530tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3233f7cfd03f403d30f70fd03c4031f0c7c3000c0c3030f30f1
noncomputable def c2530tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfff3b3ce3f3800fc33bff2033b3f2c3c83f23fc83ce
noncomputable def c2530t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2530tl c2530tr
noncomputable def c2530S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2530t⟩
theorem c2530tl_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tl.values = true := by
  decide +kernel
theorem c2530tr_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530tr.values = true := by
  decide +kernel
theorem c2530t_closed : every (GhostNGram.checkLocal c2530M c2530S 1) c2530t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2530tl c2530tr (by decide +kernel) c2530tl_closed c2530tr_closed
noncomputable def c2530 : VerifiedNonhalting4 := ⟨c2530M,
  GhostNGram.check_neverHalts c2530M c2530S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2530t_closed)⟩
noncomputable def c2531M : Machine 4 := unpackMachine4 7694868677
noncomputable def c2531tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa9c80725dd000a395da94002ca576a50001795ca04a9380002810000000ca04a9380037950153294af400548072bd00152394af40002800048c00000000601272800018000012bcaf00002caf24dc
noncomputable def c2531tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x21295e4dca9a000393f2a69294a4bca9a007292f2a68394a4bc0080e579370152392e9980548e57cca0153295f3280004aed8162a7329497740548000382015201be878054ca4ba66
noncomputable def c2531t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 729219933661) c2531tl c2531tr
noncomputable def c2531S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x94ae395e5794a521ca401c80018000), (unpackWindows 4 3 5 0x152549c0028000), c2531t⟩
theorem c2531tl_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531tl.values = true := by
  decide +kernel
theorem c2531tr_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531tr.values = true := by
  decide +kernel
theorem c2531t_closed : every (GhostNGram.checkLocal c2531M c2531S 2) c2531t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 729219933661) c2531tl c2531tr (by decide +kernel) c2531tl_closed c2531tr_closed
noncomputable def c2531 : VerifiedNonhalting4 := ⟨c2531M,
  GhostNGram.check_neverHalts c2531M c2531S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2531t_closed)⟩
noncomputable def c2532M : Machine 4 := unpackMachine4 10254868677
noncomputable def c2532tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c4cf1f3c7c3c00c3c3030f3c31
noncomputable def c2532tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3f3bfce033ff32f0c83323cc83ce
noncomputable def c2532t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2532tl c2532tr
noncomputable def c2532S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2532t⟩
theorem c2532tl_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tl.values = true := by
  decide +kernel
theorem c2532tr_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532tr.values = true := by
  decide +kernel
theorem c2532t_closed : every (GhostNGram.checkLocal c2532M c2532S 1) c2532t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2532tl c2532tr (by decide +kernel) c2532tl_closed c2532tr_closed
noncomputable def c2532 : VerifiedNonhalting4 := ⟨c2532M,
  GhostNGram.check_neverHalts c2532M c2532S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2532t_closed)⟩
noncomputable def c2533M : Machine 4 := unpackMachine4 14094868677
noncomputable def c2533t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30ffff380ffcf3bc320f38fce33f40f1c3c4c3c00c3c30f0c7cfd
noncomputable def c2533S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2533t⟩
theorem c2533t_closed : every (GhostNGram.checkLocal c2533M c2533S 1) c2533t.values = true := by
  decide +kernel
noncomputable def c2533 : VerifiedNonhalting4 := ⟨c2533M,
  GhostNGram.check_neverHalts c2533M c2533S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2533t_closed)⟩
noncomputable def c2534M : Machine 4 := unpackMachine4 15374868677
noncomputable def c2534tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f130f4cfd30c7c3100c3c3030f00f1
noncomputable def c2534tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30ffff3803f03ff3ce033b0ce0f38fce
noncomputable def c2534t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2534tl c2534tr
noncomputable def c2534S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2534t⟩
theorem c2534tl_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tl.values = true := by
  decide +kernel
theorem c2534tr_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534tr.values = true := by
  decide +kernel
theorem c2534t_closed : every (GhostNGram.checkLocal c2534M c2534S 1) c2534t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2534tl c2534tr (by decide +kernel) c2534tl_closed c2534tr_closed
noncomputable def c2534 : VerifiedNonhalting4 := ⟨c2534M,
  GhostNGram.check_neverHalts c2534M c2534S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2534t_closed)⟩
noncomputable def c2535M : Machine 4 := unpackMachine4 20494868677
noncomputable def c2535tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc3f3f003fc03ff0fc3c033f0000c3f0303c3c0f3f0
noncomputable def c2535tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff7f0fd0cff4f3fd003c40ff10cff03ffcfc0c4f0fd
noncomputable def c2535tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c2535tll c2535tlr
noncomputable def c2535trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfce0ff3833ce3cf3bf3ce3c0c80ff20fff4fffdffff4f0ce
noncomputable def c2535trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fffc3ff03ffccffff03fc03fffff3bc03f303fcc3ff
noncomputable def c2535tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65486) c2535trl c2535trr
noncomputable def c2535t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2535tl c2535tr
noncomputable def c2535S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2535t⟩
theorem c2535tll_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535tll.values = true := by
  decide +kernel
theorem c2535tlr_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535tlr.values = true := by
  decide +kernel
theorem c2535tl_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c2535tll c2535tlr (by decide +kernel) c2535tll_closed c2535tlr_closed
theorem c2535trl_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535trl.values = true := by
  decide +kernel
theorem c2535trr_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535trr.values = true := by
  decide +kernel
theorem c2535tr_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65486) c2535trl c2535trr (by decide +kernel) c2535trl_closed c2535trr_closed
theorem c2535t_closed : every (GhostNGram.checkLocal c2535M c2535S 2) c2535t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2535tl c2535tr (by decide +kernel) c2535tl_closed c2535tr_closed
noncomputable def c2535 : VerifiedNonhalting4 := ⟨c2535M,
  GhostNGram.check_neverHalts c2535M c2535S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2535t_closed)⟩
noncomputable def c2536M : Machine 4 := unpackMachine4 1310868677
noncomputable def c2536tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03c3c3f0c3f0f0fc0303c303c3c0f0000c3c030fc0c003f0
noncomputable def c2536tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcfc7f0f10cfc4f3f1fc0c400f10cff0f3fcfcff0f0f1
noncomputable def c2536tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258300) c2536tll c2536tlr
noncomputable def c2536trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f0ce0cf3bf032fc038f0ce3c3f7f0fd0ffc4fff1fffc4f032
noncomputable def c2536trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3c0f0f0fc3cff0f0cc3cf30ffcf38f00ffc03ff30f
noncomputable def c2536tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62414) c2536trl c2536trr
noncomputable def c2536t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c2536tl c2536tr
noncomputable def c2536S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2536t⟩
theorem c2536tll_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536tll.values = true := by
  decide +kernel
theorem c2536tlr_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536tlr.values = true := by
  decide +kernel
theorem c2536tl_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258300) c2536tll c2536tlr (by decide +kernel) c2536tll_closed c2536tlr_closed
theorem c2536trl_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536trl.values = true := by
  decide +kernel
theorem c2536trr_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536trr.values = true := by
  decide +kernel
theorem c2536tr_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62414) c2536trl c2536trr (by decide +kernel) c2536trl_closed c2536trr_closed
theorem c2536t_closed : every (GhostNGram.checkLocal c2536M c2536S 2) c2536t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c2536tl c2536tr (by decide +kernel) c2536tl_closed c2536tr_closed
noncomputable def c2536 : VerifiedNonhalting4 := ⟨c2536M,
  GhostNGram.check_neverHalts c2536M c2536S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2536t_closed)⟩
noncomputable def c2537M : Machine 4 := unpackMachine4 2590868677
noncomputable def c2537tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf1cc3f0c031fc0c4303c000c33030fc0c030fc
noncomputable def c2537tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf032f03f4f0fdfc3f7c3f100fc703f130fc4c0fd
noncomputable def c2537tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c2537tll c2537tlr
noncomputable def c2537trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300fccf38f3cefcf38f00eccfc8f3f2fcfc833ce
noncomputable def c2537trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc3f3f0f3fc3fcf0f03c3f0f0f33c3c3f0f
noncomputable def c2537tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208911) c2537trl c2537trr
noncomputable def c2537t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13298) c2537tl c2537tr
noncomputable def c2537S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2537t⟩
theorem c2537tll_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tll.values = true := by
  decide +kernel
theorem c2537tlr_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tlr.values = true := by
  decide +kernel
theorem c2537tl_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c2537tll c2537tlr (by decide +kernel) c2537tll_closed c2537tlr_closed
theorem c2537trl_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537trl.values = true := by
  decide +kernel
theorem c2537trr_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537trr.values = true := by
  decide +kernel
theorem c2537tr_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208911) c2537trl c2537trr (by decide +kernel) c2537trl_closed c2537trr_closed
theorem c2537t_closed : every (GhostNGram.checkLocal c2537M c2537S 2) c2537t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13298) c2537tl c2537tr (by decide +kernel) c2537tl_closed c2537tr_closed
noncomputable def c2537 : VerifiedNonhalting4 := ⟨c2537M,
  GhostNGram.check_neverHalts c2537M c2537S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2537t_closed)⟩
noncomputable def c2538M : Machine 4 := unpackMachine4 7710868677
noncomputable def c2538tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc3f0f0ff3c3f3f0ff0c3f330000c3f030030c3ff30
noncomputable def c2538tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3f3f33cffcf3f0fc0f0f0fc3c3c0f3f03c030f3fc3c
noncomputable def c2538tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c2538tlll c2538tllr
noncomputable def c2538tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c4f0f1fc3c4fcf1fccc7ff31ffff3f031ff0c400f1
noncomputable def c2538tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3f7ff3d3c3f7f0fdfc0f7fc3dfcfc4fff1fffc7f33d
noncomputable def c2538tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62449) c2538tlrl c2538tlrr
noncomputable def c2538tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c2538tll c2538tlr
noncomputable def c2538trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccc8fc32ff0c83332ffff4f0323cff7f3fd3fff7f032
noncomputable def c2538trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcc3bfff2fc03bfc0efc3cbfcf20fcc8ff32ffccbf3f2
noncomputable def c2538trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258866) c2538trll c2538trlr
noncomputable def c2538trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3bf3ce0ff38ffceff33833ce3c33bf0ce3f338f3ce
noncomputable def c2538trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffc3c0f0f0fc3cff0f0cc3cf30ffc03cfc0fff03ff30f
noncomputable def c2538trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61455) c2538trrl c2538trrr
noncomputable def c2538tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261902) c2538trl c2538trr
noncomputable def c2538t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c2538tl c2538tr
noncomputable def c2538S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2538t⟩
theorem c2538tlll_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tlll.values = true := by
  decide +kernel
theorem c2538tllr_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tllr.values = true := by
  decide +kernel
theorem c2538tll_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c2538tlll c2538tllr (by decide +kernel) c2538tlll_closed c2538tllr_closed
theorem c2538tlrl_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tlrl.values = true := by
  decide +kernel
theorem c2538tlrr_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tlrr.values = true := by
  decide +kernel
theorem c2538tlr_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62449) c2538tlrl c2538tlrr (by decide +kernel) c2538tlrl_closed c2538tlrr_closed
theorem c2538tl_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c2538tll c2538tlr (by decide +kernel) c2538tll_closed c2538tlr_closed
theorem c2538trll_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538trll.values = true := by
  decide +kernel
theorem c2538trlr_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538trlr.values = true := by
  decide +kernel
theorem c2538trl_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258866) c2538trll c2538trlr (by decide +kernel) c2538trll_closed c2538trlr_closed
theorem c2538trrl_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538trrl.values = true := by
  decide +kernel
theorem c2538trrr_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538trrr.values = true := by
  decide +kernel
theorem c2538trr_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61455) c2538trrl c2538trrr (by decide +kernel) c2538trrl_closed c2538trrr_closed
theorem c2538tr_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261902) c2538trl c2538trr (by decide +kernel) c2538trl_closed c2538trr_closed
theorem c2538t_closed : every (GhostNGram.checkLocal c2538M c2538S 2) c2538t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c2538tl c2538tr (by decide +kernel) c2538tl_closed c2538tr_closed
noncomputable def c2538 : VerifiedNonhalting4 := ⟨c2538M,
  GhostNGram.check_neverHalts c2538M c2538S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2538t_closed)⟩
noncomputable def c2539M : Machine 4 := unpackMachine4 15390868677
noncomputable def c2539tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3f13c3f400f10cfc4f3f13c3f3f0fc000c3f0300c0f3f031
noncomputable def c2539tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcfff03f03cfc3f3f3cf3bf3ce3c0cbf00e0cf38f03f
noncomputable def c2539t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2539tl c2539tr
noncomputable def c2539S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2539t⟩
theorem c2539tl_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539tl.values = true := by
  decide +kernel
theorem c2539tr_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539tr.values = true := by
  decide +kernel
theorem c2539t_closed : every (GhostNGram.checkLocal c2539M c2539S 2) c2539t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2539tl c2539tr (by decide +kernel) c2539tl_closed c2539tr_closed
noncomputable def c2539 : VerifiedNonhalting4 := ⟨c2539M,
  GhostNGram.check_neverHalts c2539M c2539S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2539t_closed)⟩
noncomputable def c2540M : Machine 4 := unpackMachine4 16670868677
noncomputable def c2540tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f23c3f7f0fd3c0cbf031000c3f0300c0f000f1
noncomputable def c2540tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcfc3f3f3fcfff3cefcfc833ce3cf380f3f
noncomputable def c2540t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62450) c2540tl c2540tr
noncomputable def c2540S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2540t⟩
theorem c2540tl_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540tl.values = true := by
  decide +kernel
theorem c2540tr_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540tr.values = true := by
  decide +kernel
theorem c2540t_closed : every (GhostNGram.checkLocal c2540M c2540S 2) c2540t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62450) c2540tl c2540tr (by decide +kernel) c2540tl_closed c2540tr_closed
noncomputable def c2540 : VerifiedNonhalting4 := ⟨c2540M,
  GhostNGram.check_neverHalts c2540M c2540S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2540t_closed)⟩
noncomputable def c2541M : Machine 4 := unpackMachine4 20510868677
noncomputable def c2541tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc0303c033c3fcf0fcfc3ff30003c3fc30000c3f030fccc3f0f0
noncomputable def c2541tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cfc3f3f0f0fcfc3f00cfcffcf000fc0f0f3fc3cfccf030fc
noncomputable def c2541tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258108) c2541tlll c2541tllr
noncomputable def c2541tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcfc7fff1fc3c7fcf100fc7f331ffcc7f031fcff3fffcff0c400f1
noncomputable def c2541tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffdffff7fcfd3cff7f3fd3c3f7f0fdff0f7f33dffcf4fcfd
noncomputable def c2541tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c2541tlrl c2541tlrr
noncomputable def c2541tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261372) c2541tll c2541tlr
noncomputable def c2541trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc8300efc3cbfcf2fcfcbf3323fccbfc32fc0c8fc323cccbff32
noncomputable def c2541trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff0e3c33bf30e0fc38ff0eff038330efc0383c0e3f038f30e
noncomputable def c2541trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61454) c2541trll c2541trlr
noncomputable def c2541trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f3c0fcffcefff38003f3cf3bf3ce3f33bfcce0cf383fce
noncomputable def c2541trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff3fffcfff33f03cfc3f3fff0fc333f030fc3c3f3f0fcf33f
noncomputable def c2541trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258111) c2541trrl c2541trrr
noncomputable def c2541tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c2541trl c2541trr
noncomputable def c2541t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2541tl c2541tr
noncomputable def c2541S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xfcf0c0), c2541t⟩
theorem c2541tlll_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541tlll.values = true := by
  decide +kernel
theorem c2541tllr_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541tllr.values = true := by
  decide +kernel
theorem c2541tll_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258108) c2541tlll c2541tllr (by decide +kernel) c2541tlll_closed c2541tllr_closed
theorem c2541tlrl_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541tlrl.values = true := by
  decide +kernel
theorem c2541tlrr_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541tlrr.values = true := by
  decide +kernel
theorem c2541tlr_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c2541tlrl c2541tlrr (by decide +kernel) c2541tlrl_closed c2541tlrr_closed
theorem c2541tl_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261372) c2541tll c2541tlr (by decide +kernel) c2541tll_closed c2541tlr_closed
theorem c2541trll_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541trll.values = true := by
  decide +kernel
theorem c2541trlr_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541trlr.values = true := by
  decide +kernel
theorem c2541trl_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61454) c2541trll c2541trlr (by decide +kernel) c2541trll_closed c2541trlr_closed
theorem c2541trrl_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541trrl.values = true := by
  decide +kernel
theorem c2541trrr_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541trrr.values = true := by
  decide +kernel
theorem c2541trr_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258111) c2541trrl c2541trrr (by decide +kernel) c2541trrl_closed c2541trrr_closed
theorem c2541tr_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c2541trl c2541trr (by decide +kernel) c2541trl_closed c2541trr_closed
theorem c2541t_closed : every (GhostNGram.checkLocal c2541M c2541S 2) c2541t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2541tl c2541tr (by decide +kernel) c2541tl_closed c2541tr_closed
noncomputable def c2541 : VerifiedNonhalting4 := ⟨c2541M,
  GhostNGram.check_neverHalts c2541M c2541S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2541t_closed)⟩
noncomputable def c2542M : Machine 4 := unpackMachine4 1326868677
noncomputable def c2542tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c4c3c00c3c30c0f3c31
noncomputable def c2542tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fffe333f3fe30cbc320ff8ffe
noncomputable def c2542t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2542tl c2542tr
noncomputable def c2542S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2542t⟩
theorem c2542tl_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542tl.values = true := by
  decide +kernel
theorem c2542tr_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542tr.values = true := by
  decide +kernel
theorem c2542t_closed : every (GhostNGram.checkLocal c2542M c2542S 1) c2542t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2542tl c2542tr (by decide +kernel) c2542tl_closed c2542tr_closed
noncomputable def c2542 : VerifiedNonhalting4 := ⟨c2542M,
  GhostNGram.check_neverHalts c2542M c2542S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2542t_closed)⟩
noncomputable def c2543M : Machine 4 := unpackMachine4 2606868677
noncomputable def c2543tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3233f7cfd03f703df0f70fd03c7031f0c7c3000c0c3030f30f1
noncomputable def c2543tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffffb3fe3ffbc0ff3fbff233fb3f2f3c83f23fc83fe
noncomputable def c2543t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2543tl c2543tr
noncomputable def c2543S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2543t⟩
theorem c2543tl_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tl.values = true := by
  decide +kernel
theorem c2543tr_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543tr.values = true := by
  decide +kernel
theorem c2543t_closed : every (GhostNGram.checkLocal c2543M c2543S 1) c2543t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2543tl c2543tr (by decide +kernel) c2543tl_closed c2543tr_closed
noncomputable def c2543 : VerifiedNonhalting4 := ⟨c2543M,
  GhostNGram.check_neverHalts c2543M c2543S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2543t_closed)⟩
noncomputable def c2544M : Machine 4 := unpackMachine4 7726868677
noncomputable def c2544tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3d33f7f3cf0c40f1f0f033c00c3c3030f0f3c
noncomputable def c2544tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cffefffbc0f33fbcfef0c8cf2f3c83fe
noncomputable def c2544t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2544tl c2544tr
noncomputable def c2544S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2544t⟩
theorem c2544tl_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tl.values = true := by
  decide +kernel
theorem c2544tr_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544tr.values = true := by
  decide +kernel
theorem c2544t_closed : every (GhostNGram.checkLocal c2544M c2544S 1) c2544t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2544tl c2544tr (by decide +kernel) c2544tl_closed c2544tr_closed
noncomputable def c2544 : VerifiedNonhalting4 := ⟨c2544M,
  GhostNGram.check_neverHalts c2544M c2544S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2544t_closed)⟩
noncomputable def c2545M : Machine 4 := unpackMachine4 14126868677
noncomputable def c2545t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff3ffbc320ffbffe33f7c3103c4c3c00c3c30f0f3cfd
noncomputable def c2545S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2545t⟩
theorem c2545t_closed : every (GhostNGram.checkLocal c2545M c2545S 1) c2545t.values = true := by
  decide +kernel
noncomputable def c2545 : VerifiedNonhalting4 := ⟨c2545M,
  GhostNGram.check_neverHalts c2545M c2545S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2545t_closed)⟩
noncomputable def c2546M : Machine 4 := unpackMachine4 15406868677
noncomputable def c2546tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f7c3d33f7c3100c3c3030f00f1
noncomputable def c2546tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33fcffe33fbcfe0ffbffe
noncomputable def c2546t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2546tl c2546tr
noncomputable def c2546S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2546t⟩
theorem c2546tl_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tl.values = true := by
  decide +kernel
theorem c2546tr_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546tr.values = true := by
  decide +kernel
theorem c2546t_closed : every (GhostNGram.checkLocal c2546M c2546S 1) c2546t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2546tl c2546tr (by decide +kernel) c2546tl_closed c2546tr_closed
noncomputable def c2546 : VerifiedNonhalting4 := ⟨c2546M,
  GhostNGram.check_neverHalts c2546M c2546S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2546t_closed)⟩
noncomputable def c2547M : Machine 4 := unpackMachine4 1342868677
noncomputable def c2547tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff300fc00ff0303c000c3f030000f000fc
noncomputable def c2547tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0cbf0fd0c0cb00f13c0c7f031003c4f0fd
noncomputable def c2547tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246780) c2547tll c2547tlr
noncomputable def c2547tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff3c3fcf3ff3c0fcf30f3fc3cfc3f3c03cf0033f00cf3cff830fecc3f833fefcffb03cf
noncomputable def c2547t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c2547tl c2547tr
noncomputable def c2547S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3c3f0cc00), c2547t⟩
theorem c2547tll_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tll.values = true := by
  decide +kernel
theorem c2547tlr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tlr.values = true := by
  decide +kernel
theorem c2547tl_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246780) c2547tll c2547tlr (by decide +kernel) c2547tll_closed c2547tlr_closed
theorem c2547tr_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547tr.values = true := by
  decide +kernel
theorem c2547t_closed : every (GhostNGram.checkLocal c2547M c2547S 2) c2547t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c2547tl c2547tr (by decide +kernel) c2547tl_closed c2547tr_closed
noncomputable def c2547 : VerifiedNonhalting4 := ⟨c2547M,
  GhostNGram.check_neverHalts c2547M c2547S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2547t_closed)⟩
noncomputable def c2548M : Machine 4 := unpackMachine4 7742868677
noncomputable def c2548tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcf03f3c3fcf0303c000c3f03003cc00f3c
noncomputable def c2548tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffff7f3fd3fff7f0fd003c40cf13c3f4f3fd
noncomputable def c2548tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258097) c2548tll c2548tlr
noncomputable def c2548tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff3c3fcf3ff3ffffe0fff8fffe03f3cf3fefffc833fe0ffc833f23cfcbf3f23ffcbf3fe
noncomputable def c2548t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61490) c2548tl c2548tr
noncomputable def c2548S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2548t⟩
theorem c2548tll_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tll.values = true := by
  decide +kernel
theorem c2548tlr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tlr.values = true := by
  decide +kernel
theorem c2548tl_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258097) c2548tll c2548tlr (by decide +kernel) c2548tll_closed c2548tlr_closed
theorem c2548tr_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548tr.values = true := by
  decide +kernel
theorem c2548t_closed : every (GhostNGram.checkLocal c2548M c2548S 2) c2548t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61490) c2548tl c2548tr (by decide +kernel) c2548tl_closed c2548tr_closed
noncomputable def c2548 : VerifiedNonhalting4 := ⟨c2548M,
  GhostNGram.check_neverHalts c2548M c2548S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2548t_closed)⟩
noncomputable def c2549M : Machine 4 := unpackMachine4 14142868677
noncomputable def c2549tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f032fc3f4f032003c7f3fcfc0c4f0fd0cff0f0fcfc3f0303c000c3f030fc0f0f3fc
noncomputable def c2549tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ffffffff03ffcf3fffcffc3ffffc3fff3fe3c3fc33fe3c3fbf0fe3cff833ff
noncomputable def c2549t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258110) c2549tl c2549tr
noncomputable def c2549S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2549t⟩
theorem c2549tl_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tl.values = true := by
  decide +kernel
theorem c2549tr_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549tr.values = true := by
  decide +kernel
theorem c2549t_closed : every (GhostNGram.checkLocal c2549M c2549S 2) c2549t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258110) c2549tl c2549tr (by decide +kernel) c2549tl_closed c2549tr_closed
noncomputable def c2549 : VerifiedNonhalting4 := ⟨c2549M,
  GhostNGram.check_neverHalts c2549M c2549S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2549t_closed)⟩
noncomputable def c2550M : Machine 4 := unpackMachine4 16702868677
noncomputable def c2550t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ffff0fffcfffffcff833fe3cff80ffffc3f400f13c3f4303c000c3f030fc0c4f032
noncomputable def c2550S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2550t⟩
theorem c2550t_closed : every (GhostNGram.checkLocal c2550M c2550S 2) c2550t.values = true := by
  decide +kernel
noncomputable def c2550 : VerifiedNonhalting4 := ⟨c2550M,
  GhostNGram.check_neverHalts c2550M c2550S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2550t_closed)⟩
noncomputable def c2551M : Machine 4 := unpackMachine4 20542868677
noncomputable def c2551tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff13c3f7f0313fff3fffc003c433fc03ff00ff0000c3f0300c0f03ffc
noncomputable def c2551tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc0fffffff833ff0fffff3fe0fff833fe3c0c8f0fe3cff8fffe
noncomputable def c2551t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2551tl c2551tr
noncomputable def c2551S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2551t⟩
theorem c2551tl_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tl.values = true := by
  decide +kernel
theorem c2551tr_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551tr.values = true := by
  decide +kernel
theorem c2551t_closed : every (GhostNGram.checkLocal c2551M c2551S 2) c2551t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2551tl c2551tr (by decide +kernel) c2551tl_closed c2551tr_closed
noncomputable def c2551 : VerifiedNonhalting4 := ⟨c2551M,
  GhostNGram.check_neverHalts c2551M c2551S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2551t_closed)⟩
noncomputable def c2552M : Machine 4 := unpackMachine4 1285276677
noncomputable def c2552tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c70fcf0c40f130f3c3c00c3030f0c00fc
noncomputable def c2552tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fc32f3c4cfdf3f4c0e
noncomputable def c2552t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2552tl c2552tr
noncomputable def c2552S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2552t⟩
theorem c2552tl_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tl.values = true := by
  decide +kernel
theorem c2552tr_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552tr.values = true := by
  decide +kernel
theorem c2552t_closed : every (GhostNGram.checkLocal c2552M c2552S 1) c2552t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2552tl c2552tr (by decide +kernel) c2552tl_closed c2552tr_closed
noncomputable def c2552 : VerifiedNonhalting4 := ⟨c2552M,
  GhostNGram.check_neverHalts c2552M c2552S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2552t_closed)⟩
noncomputable def c2553M : Machine 4 := unpackMachine4 1291676677
noncomputable def c2553tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c40fc00c3c3030f30fc
noncomputable def c2553tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0ef3f7032f0c83cf
noncomputable def c2553t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2553tl c2553tr
noncomputable def c2553S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2553t⟩
theorem c2553tl_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tl.values = true := by
  decide +kernel
theorem c2553tr_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553tr.values = true := by
  decide +kernel
theorem c2553t_closed : every (GhostNGram.checkLocal c2553M c2553S 1) c2553t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2553tl c2553tr (by decide +kernel) c2553tl_closed c2553tr_closed
noncomputable def c2553 : VerifiedNonhalting4 := ⟨c2553M,
  GhostNGram.check_neverHalts c2553M c2553S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2553t_closed)⟩
noncomputable def c2554M : Machine 4 := unpackMachine4 1301276677
noncomputable def c2554tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf103f30fcf0c703c00c3c3000f0c3c
noncomputable def c2554tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3fc3233f7cfd30c8c0e
noncomputable def c2554t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c2554tl c2554tr
noncomputable def c2554S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2554t⟩
theorem c2554tl_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554tl.values = true := by
  decide +kernel
theorem c2554tr_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554tr.values = true := by
  decide +kernel
theorem c2554t_closed : every (GhostNGram.checkLocal c2554M c2554S 1) c2554t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c2554tl c2554tr (by decide +kernel) c2554tl_closed c2554tr_closed
noncomputable def c2554 : VerifiedNonhalting4 := ⟨c2554M,
  GhostNGram.check_neverHalts c2554M c2554S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2554t_closed)⟩
noncomputable def c2555M : Machine 4 := unpackMachine4 1307676677
noncomputable def c2555tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7c3103c70f103f30fc00c3c3030f0c31
noncomputable def c2555tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003b00ec0c8c32f0c8c0e
noncomputable def c2555t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2555tl c2555tr
noncomputable def c2555S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2555t⟩
theorem c2555tl_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tl.values = true := by
  decide +kernel
theorem c2555tr_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555tr.values = true := by
  decide +kernel
theorem c2555t_closed : every (GhostNGram.checkLocal c2555M c2555S 1) c2555t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2555tl c2555tr (by decide +kernel) c2555tl_closed c2555tr_closed
noncomputable def c2555 : VerifiedNonhalting4 := ⟨c2555M,
  GhostNGram.check_neverHalts c2555M c2555S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2555t_closed)⟩
noncomputable def c2556M : Machine 4 := unpackMachine4 1310876677
noncomputable def c2556tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1c3c40fc00c3c3030f30fc
noncomputable def c2556tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f00ff0c8c0e003c3cf
noncomputable def c2556t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2556tl c2556tr
noncomputable def c2556S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2556t⟩
theorem c2556tl_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556tl.values = true := by
  decide +kernel
theorem c2556tr_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556tr.values = true := by
  decide +kernel
theorem c2556t_closed : every (GhostNGram.checkLocal c2556M c2556S 1) c2556t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2556tl c2556tr (by decide +kernel) c2556tl_closed c2556tr_closed
noncomputable def c2556 : VerifiedNonhalting4 := ⟨c2556M,
  GhostNGram.check_neverHalts c2556M c2556S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2556t_closed)⟩
noncomputable def c2557M : Machine 4 := unpackMachine4 1317276677
noncomputable def c2557t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3cc3ef3f7c320f3f0f1f0c40f103f0030f0c0c3cc3f0cfd
noncomputable def c2557S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2557t⟩
theorem c2557t_closed : every (GhostNGram.checkLocal c2557M c2557S 1) c2557t.values = true := by
  decide +kernel
noncomputable def c2557 : VerifiedNonhalting4 := ⟨c2557M,
  GhostNGram.check_neverHalts c2557M c2557S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2557t_closed)⟩
noncomputable def c2558M : Machine 4 := unpackMachine4 1320476677
noncomputable def c2558t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3cc3ef3f7c320f3f0f1f0c40f103f0030f0c0c3cc3f0cfd
noncomputable def c2558S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2558t⟩
theorem c2558t_closed : every (GhostNGram.checkLocal c2558M c2558S 1) c2558t.values = true := by
  decide +kernel
noncomputable def c2558 : VerifiedNonhalting4 := ⟨c2558M,
  GhostNGram.check_neverHalts c2558M c2558S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2558t_closed)⟩
noncomputable def c2559M : Machine 4 := unpackMachine4 1323676677
noncomputable def c2559t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3cc3ef3f7c320f3f0f1f0c40f103f0030f0c0c3cc3f0cfd
noncomputable def c2559S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2559t⟩
theorem c2559t_closed : every (GhostNGram.checkLocal c2559M c2559S 1) c2559t.values = true := by
  decide +kernel
noncomputable def c2559 : VerifiedNonhalting4 := ⟨c2559M,
  GhostNGram.check_neverHalts c2559M c2559S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2559t_closed)⟩
noncomputable def c2560M : Machine 4 := unpackMachine4 1333276677
noncomputable def c2560t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3cc3ef3f7c320f3f0f1f0c40f103f0030f0c0c3cc3f0cfd
noncomputable def c2560S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2560t⟩
theorem c2560t_closed : every (GhostNGram.checkLocal c2560M c2560S 1) c2560t.values = true := by
  decide +kernel
noncomputable def c2560 : VerifiedNonhalting4 := ⟨c2560M,
  GhostNGram.check_neverHalts c2560M c2560S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2560t_closed)⟩
noncomputable def c2561M : Machine 4 := unpackMachine4 1339676677
noncomputable def c2561tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfdf0c80f1c3c4cfd03f30fc00c3c3030f3c31
noncomputable def c2561tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf30f80fecfc8ff2ffcb0fe
noncomputable def c2561t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2561tl c2561tr
noncomputable def c2561S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2561t⟩
theorem c2561tl_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tl.values = true := by
  decide +kernel
theorem c2561tr_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561tr.values = true := by
  decide +kernel
theorem c2561t_closed : every (GhostNGram.checkLocal c2561M c2561S 1) c2561t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2561tl c2561tr (by decide +kernel) c2561tl_closed c2561tr_closed
noncomputable def c2561 : VerifiedNonhalting4 := ⟨c2561M,
  GhostNGram.check_neverHalts c2561M c2561S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2561t_closed)⟩
noncomputable def c2562M : Machine 4 := unpackMachine4 1342876677
noncomputable def c2562tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f7c3103c70f130f00fc00c3c3000f30fc
noncomputable def c2562tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf30cbc3230fb0cf
noncomputable def c2562t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2562tl c2562tr
noncomputable def c2562S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2562t⟩
theorem c2562tl_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tl.values = true := by
  decide +kernel
theorem c2562tr_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562tr.values = true := by
  decide +kernel
theorem c2562t_closed : every (GhostNGram.checkLocal c2562M c2562S 1) c2562t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2562tl c2562tr (by decide +kernel) c2562tl_closed c2562tr_closed
noncomputable def c2562 : VerifiedNonhalting4 := ⟨c2562M,
  GhostNGram.check_neverHalts c2562M c2562S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2562t_closed)⟩
noncomputable def c2563M : Machine 4 := unpackMachine4 2818076677
noncomputable def c2563tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fdc3c403dc3f4031f0c7c3000c0c3030f00f1
noncomputable def c2563tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3cfc3ff0c3c3030f0c3cf0c00f
noncomputable def c2563t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2563tl c2563tr
noncomputable def c2563S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2563t⟩
theorem c2563tl_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tl.values = true := by
  decide +kernel
theorem c2563tr_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563tr.values = true := by
  decide +kernel
theorem c2563t_closed : every (GhostNGram.checkLocal c2563M c2563S 1) c2563t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2563tl c2563tr (by decide +kernel) c2563tl_closed c2563tr_closed
noncomputable def c2563 : VerifiedNonhalting4 := ⟨c2563M,
  GhostNGram.check_neverHalts c2563M c2563S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2563t_closed)⟩
noncomputable def c2564M : Machine 4 := unpackMachine4 2946076677
noncomputable def c2564tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc0fdf03f7ff3cfc0c400f103cf03f3c000c3f0300c0f0ff3c
noncomputable def c2564tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cffcf3cf3c3fcf0c33cf3cfcbf3f2fc3f4f0320cfc833c3
noncomputable def c2564t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2564tl c2564tr
noncomputable def c2564S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2564t⟩
theorem c2564tl_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564tl.values = true := by
  decide +kernel
theorem c2564tr_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564tr.values = true := by
  decide +kernel
theorem c2564t_closed : every (GhostNGram.checkLocal c2564M c2564S 2) c2564t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2564tl c2564tr (by decide +kernel) c2564tl_closed c2564tr_closed
noncomputable def c2564 : VerifiedNonhalting4 := ⟨c2564M,
  GhostNGram.check_neverHalts c2564M c2564S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2564t_closed)⟩
noncomputable def c2565M : Machine 4 := unpackMachine4 3458076677
noncomputable def c2565tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfdf3f40fdc3c703dc3f7031f0c7c3000c0c3030f00f1
noncomputable def c2565tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf333fccfcf3cff3ffcc3f333cfcf3cfcfc0f
noncomputable def c2565t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2565tl c2565tr
noncomputable def c2565S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2565t⟩
theorem c2565tl_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tl.values = true := by
  decide +kernel
theorem c2565tr_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565tr.values = true := by
  decide +kernel
theorem c2565t_closed : every (GhostNGram.checkLocal c2565M c2565S 1) c2565t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2565tl c2565tr (by decide +kernel) c2565tl_closed c2565tr_closed
noncomputable def c2565 : VerifiedNonhalting4 := ⟨c2565M,
  GhostNGram.check_neverHalts c2565M c2565S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2565t_closed)⟩
noncomputable def c2566M : Machine 4 := unpackMachine4 3845276677
noncomputable def c2566tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c4c3c00c3c3000f3c31
noncomputable def c2566tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0ce30cbc3203383cf
noncomputable def c2566t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2566tl c2566tr
noncomputable def c2566S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2566t⟩
theorem c2566tl_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tl.values = true := by
  decide +kernel
theorem c2566tr_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566tr.values = true := by
  decide +kernel
theorem c2566t_closed : every (GhostNGram.checkLocal c2566M c2566S 1) c2566t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2566tl c2566tr (by decide +kernel) c2566tl_closed c2566tr_closed
noncomputable def c2566 : VerifiedNonhalting4 := ⟨c2566M,
  GhostNGram.check_neverHalts c2566M c2566S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2566t_closed)⟩
noncomputable def c2567M : Machine 4 := unpackMachine4 3851676677
noncomputable def c2567tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c3030f3c31
noncomputable def c2567tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cef0c800e03383cf
noncomputable def c2567t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2567tl c2567tr
noncomputable def c2567S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2567t⟩
theorem c2567tl_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tl.values = true := by
  decide +kernel
theorem c2567tr_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567tr.values = true := by
  decide +kernel
theorem c2567t_closed : every (GhostNGram.checkLocal c2567M c2567S 1) c2567t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2567tl c2567tr (by decide +kernel) c2567tl_closed c2567tr_closed
noncomputable def c2567 : VerifiedNonhalting4 := ⟨c2567M,
  GhostNGram.check_neverHalts c2567M c2567S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2567t_closed)⟩
noncomputable def c2568M : Machine 4 := unpackMachine4 3854876677
noncomputable def c2568tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c3030f3c31
noncomputable def c2568tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3c00ff0c80cec3383cf
noncomputable def c2568t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2568tl c2568tr
noncomputable def c2568S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2568t⟩
theorem c2568tl_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tl.values = true := by
  decide +kernel
theorem c2568tr_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568tr.values = true := by
  decide +kernel
theorem c2568t_closed : every (GhostNGram.checkLocal c2568M c2568S 1) c2568t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2568tl c2568tr (by decide +kernel) c2568tl_closed c2568tr_closed
noncomputable def c2568 : VerifiedNonhalting4 := ⟨c2568M,
  GhostNGram.check_neverHalts c2568M c2568S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2568t_closed)⟩
noncomputable def c2569M : Machine 4 := unpackMachine4 3861276677
noncomputable def c2569tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xa9b80725e5000a3965a94002ca596a500019964a04a9380002810000000ca04a9380037950153294b3400548072cd00152394b340002800048c00000000601272800018000012ccb300002cb324e4
noncomputable def c2569tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x152392e97c054ca4ba5f00012cb605c0548e59bca01532966f28054806fa1f002129664d8a9a4a5292e002039664d8a9a007292e2a6f294979405480003822a68394a4b8a9a000393e
noncomputable def c2569t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 728951498213) c2569tl c2569tr
noncomputable def c2569S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x94b239665994a521ca401c80018000), (unpackWindows 4 3 5 0x152549c0028000), c2569t⟩
theorem c2569tl_closed : every (GhostNGram.checkLocal c2569M c2569S 2) c2569tl.values = true := by
  decide +kernel
theorem c2569tr_closed : every (GhostNGram.checkLocal c2569M c2569S 2) c2569tr.values = true := by
  decide +kernel
theorem c2569t_closed : every (GhostNGram.checkLocal c2569M c2569S 2) c2569t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 728951498213) c2569tl c2569tr (by decide +kernel) c2569tl_closed c2569tr_closed
noncomputable def c2569 : VerifiedNonhalting4 := ⟨c2569M,
  GhostNGram.check_neverHalts c2569M c2569S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2569t_closed)⟩
noncomputable def c2570M : Machine 4 := unpackMachine4 3867676677
noncomputable def c2570tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd03c4cf1f3c7c3c00c3c3030f3c31
noncomputable def c2570tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcfc3383cf3f3ff32f0c83323cc80ce
noncomputable def c2570t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2570tl c2570tr
noncomputable def c2570S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2570t⟩
theorem c2570tl_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tl.values = true := by
  decide +kernel
theorem c2570tr_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570tr.values = true := by
  decide +kernel
theorem c2570t_closed : every (GhostNGram.checkLocal c2570M c2570S 1) c2570t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2570tl c2570tr (by decide +kernel) c2570tl_closed c2570tr_closed
noncomputable def c2570 : VerifiedNonhalting4 := ⟨c2570M,
  GhostNGram.check_neverHalts c2570M c2570S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2570t_closed)⟩
noncomputable def c2571M : Machine 4 := unpackMachine4 3877276677
noncomputable def c2571t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcfc3fbc3203f83cf33f40f1c3c4c3c00c3c30f0c7cfd
noncomputable def c2571S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2571t⟩
theorem c2571t_closed : every (GhostNGram.checkLocal c2571M c2571S 1) c2571t.values = true := by
  decide +kernel
noncomputable def c2571 : VerifiedNonhalting4 := ⟨c2571M,
  GhostNGram.check_neverHalts c2571M c2571S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2571t_closed)⟩
noncomputable def c2572M : Machine 4 := unpackMachine4 3880476677
noncomputable def c2572tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f70f130f4cfd30c7c3100c3c3030f00f1
noncomputable def c2572tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cf00f80fec3fb0cf
noncomputable def c2572t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2572tl c2572tr
noncomputable def c2572S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2572t⟩
theorem c2572tl_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tl.values = true := by
  decide +kernel
theorem c2572tr_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572tr.values = true := by
  decide +kernel
theorem c2572t_closed : every (GhostNGram.checkLocal c2572M c2572S 1) c2572t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2572tl c2572tr (by decide +kernel) c2572tl_closed c2572tr_closed
noncomputable def c2572 : VerifiedNonhalting4 := ⟨c2572M,
  GhostNGram.check_neverHalts c2572M c2572S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2572t_closed)⟩
noncomputable def c2573M : Machine 4 := unpackMachine4 3883676677
noncomputable def c2573t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3f3cf3f3f0fe30f80fe0f3fcfdc3c4cfdf0c4030f0c0c3c03c7c32
noncomputable def c2573S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2573t⟩
theorem c2573t_closed : every (GhostNGram.checkLocal c2573M c2573S 1) c2573t.values = true := by
  decide +kernel
noncomputable def c2573 : VerifiedNonhalting4 := ⟨c2573M,
  GhostNGram.check_neverHalts c2573M c2573S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2573t_closed)⟩
noncomputable def c2574M : Machine 4 := unpackMachine4 3886876677
noncomputable def c2574tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c3030f3c31
noncomputable def c2574tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3cc0ff0c80fec3f83cf
noncomputable def c2574t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2574tl c2574tr
noncomputable def c2574S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2574t⟩
theorem c2574tl_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tl.values = true := by
  decide +kernel
theorem c2574tr_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574tr.values = true := by
  decide +kernel
theorem c2574t_closed : every (GhostNGram.checkLocal c2574M c2574S 1) c2574t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2574tl c2574tr (by decide +kernel) c2574tl_closed c2574tr_closed
noncomputable def c2574 : VerifiedNonhalting4 := ⟨c2574M,
  GhostNGram.check_neverHalts c2574M c2574S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2574t_closed)⟩
noncomputable def c2575M : Machine 4 := unpackMachine4 3893276677
noncomputable def c2575tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca040548073cd0000b3ccd390a938000281000b3cdd690002cf375ac000000006012728000180000a00012300004f33cc0
noncomputable def c2575tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x54806fa1f015239e6f380558e79bde00013cb605c0080e799b62a4e000de540028e796a501520000e08a9a00039be
noncomputable def c2575t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107451009) c2575tl c2575tr
noncomputable def c2575S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xe799e6601cc0018000), (unpackWindows 4 3 5 0x152549c0028000), c2575t⟩
theorem c2575tl_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575tl.values = true := by
  decide +kernel
theorem c2575tr_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575tr.values = true := by
  decide +kernel
theorem c2575t_closed : every (GhostNGram.checkLocal c2575M c2575S 2) c2575t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107451009) c2575tl c2575tr (by decide +kernel) c2575tl_closed c2575tr_closed
noncomputable def c2575 : VerifiedNonhalting4 := ⟨c2575M,
  GhostNGram.check_neverHalts c2575M c2575S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2575t_closed)⟩
noncomputable def c2576M : Machine 4 := unpackMachine4 3896476677
noncomputable def c2576tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f0c40f10fc4cfc00c3c3030f3cfc
noncomputable def c2576tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcfc3f83cf3f3fc3e33f7cfdf0c80fe
noncomputable def c2576t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2576tl c2576tr
noncomputable def c2576S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2576t⟩
theorem c2576tl_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576tl.values = true := by
  decide +kernel
theorem c2576tr_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576tr.values = true := by
  decide +kernel
theorem c2576t_closed : every (GhostNGram.checkLocal c2576M c2576S 1) c2576t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2576tl c2576tr (by decide +kernel) c2576tl_closed c2576tr_closed
noncomputable def c2576 : VerifiedNonhalting4 := ⟨c2576M,
  GhostNGram.check_neverHalts c2576M c2576S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2576t_closed)⟩
noncomputable def c2577M : Machine 4 := unpackMachine4 3899676677
noncomputable def c2577t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3c0fe3fcbff2c3fbc3233f7cfdf0c4030f0c0c3c03c43f2
noncomputable def c2577S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2577t⟩
theorem c2577t_closed : every (GhostNGram.checkLocal c2577M c2577S 1) c2577t.values = true := by
  decide +kernel
noncomputable def c2577 : VerifiedNonhalting4 := ⟨c2577M,
  GhostNGram.check_neverHalts c2577M c2577S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2577t_closed)⟩
noncomputable def c2578M : Machine 4 := unpackMachine4 5186076677
noncomputable def c2578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7c3100c3c3030f00f1
noncomputable def c2578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf000c00f033c3cf
noncomputable def c2578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2578tl c2578tr
noncomputable def c2578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2578t⟩
theorem c2578tl_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tl.values = true := by
  decide +kernel
theorem c2578tr_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578tr.values = true := by
  decide +kernel
theorem c2578t_closed : every (GhostNGram.checkLocal c2578M c2578S 1) c2578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2578tl c2578tr (by decide +kernel) c2578tl_closed c2578tr_closed
noncomputable def c2578 : VerifiedNonhalting4 := ⟨c2578M,
  GhostNGram.check_neverHalts c2578M c2578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2578t_closed)⟩
noncomputable def c2579M : Machine 4 := unpackMachine4 5250076677
noncomputable def c2579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f7cfdc3c40fdc3f4031f0c7c3000c0c3030f00f1
noncomputable def c2579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f3ffcfc33c3cfcf3ffc3003f3c3000c3c33f0c0cf
noncomputable def c2579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2579tl c2579tr
noncomputable def c2579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2579t⟩
theorem c2579tl_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tl.values = true := by
  decide +kernel
theorem c2579tr_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579tr.values = true := by
  decide +kernel
theorem c2579t_closed : every (GhostNGram.checkLocal c2579M c2579S 1) c2579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2579tl c2579tr (by decide +kernel) c2579tl_closed c2579tr_closed
noncomputable def c2579 : VerifiedNonhalting4 := ⟨c2579M,
  GhostNGram.check_neverHalts c2579M c2579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2579t_closed)⟩
noncomputable def c2580M : Machine 4 := unpackMachine4 5314076677
noncomputable def c2580tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c3030f3c31
noncomputable def c2580tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cff0c8003003f0cf
noncomputable def c2580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c2580tl c2580tr
noncomputable def c2580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2580t⟩
theorem c2580tl_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tl.values = true := by
  decide +kernel
theorem c2580tr_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580tr.values = true := by
  decide +kernel
theorem c2580t_closed : every (GhostNGram.checkLocal c2580M c2580S 1) c2580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c2580tl c2580tr (by decide +kernel) c2580tl_closed c2580tr_closed
noncomputable def c2580 : VerifiedNonhalting4 := ⟨c2580M,
  GhostNGram.check_neverHalts c2580M c2580S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2580t_closed)⟩
noncomputable def c2581M : Machine 4 := unpackMachine4 5506076677
noncomputable def c2581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3c40f1c3c4cf130f3c3c00c3030f0c3c31
noncomputable def c2581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cff3f7c32000f0cf
noncomputable def c2581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2581tl c2581tr
noncomputable def c2581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2581t⟩
theorem c2581tl_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tl.values = true := by
  decide +kernel
theorem c2581tr_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581tr.values = true := by
  decide +kernel
theorem c2581t_closed : every (GhostNGram.checkLocal c2581M c2581S 1) c2581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2581tl c2581tr (by decide +kernel) c2581tl_closed c2581tr_closed
noncomputable def c2581 : VerifiedNonhalting4 := ⟨c2581M,
  GhostNGram.check_neverHalts c2581M c2581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2581t_closed)⟩
noncomputable def c2582M : Machine 4 := unpackMachine4 5634076677
noncomputable def c2582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcb0f133f7cfd30c7c3100c3c3030f00f1
noncomputable def c2582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cff0c8003003f0cf
noncomputable def c2582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c2582tl c2582tr
noncomputable def c2582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2582t⟩
theorem c2582tl_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582tl.values = true := by
  decide +kernel
theorem c2582tr_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582tr.values = true := by
  decide +kernel
theorem c2582t_closed : every (GhostNGram.checkLocal c2582M c2582S 1) c2582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c2582tl c2582tr (by decide +kernel) c2582tl_closed c2582tr_closed
noncomputable def c2582 : VerifiedNonhalting4 := ⟨c2582M,
  GhostNGram.check_neverHalts c2582M c2582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2582t_closed)⟩
noncomputable def c2583M : Machine 4 := unpackMachine4 5890076677
noncomputable def c2583tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c70f133f4c3100c3c3030f3c31
noncomputable def c2583tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf00cc00f033c3cf
noncomputable def c2583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2583tl c2583tr
noncomputable def c2583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2583t⟩
theorem c2583tl_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tl.values = true := by
  decide +kernel
theorem c2583tr_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583tr.values = true := by
  decide +kernel
theorem c2583t_closed : every (GhostNGram.checkLocal c2583M c2583S 1) c2583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2583tl c2583tr (by decide +kernel) c2583tl_closed c2583tr_closed
noncomputable def c2583 : VerifiedNonhalting4 := ⟨c2583M,
  GhostNGram.check_neverHalts c2583M c2583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2583t_closed)⟩
noncomputable def c2584M : Machine 4 := unpackMachine4 5954076677
noncomputable def c2584tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc32c3c4cfdf3f7c3100c3c3030f00f1
noncomputable def c2584tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf00cc00f033c3cf
noncomputable def c2584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2584tl c2584tr
noncomputable def c2584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2584t⟩
theorem c2584tl_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584tl.values = true := by
  decide +kernel
theorem c2584tr_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584tr.values = true := by
  decide +kernel
theorem c2584t_closed : every (GhostNGram.checkLocal c2584M c2584S 1) c2584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2584tl c2584tr (by decide +kernel) c2584tl_closed c2584tr_closed
noncomputable def c2584 : VerifiedNonhalting4 := ⟨c2584M,
  GhostNGram.check_neverHalts c2584M c2584S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2584t_closed)⟩
noncomputable def c2585M : Machine 4 := unpackMachine4 6210076677
noncomputable def c2585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f70f133f7c3100c3c3030f00f1
noncomputable def c2585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3f3cf3f3f0cf00cc00f033c3cf
noncomputable def c2585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2585tl c2585tr
noncomputable def c2585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2585t⟩
theorem c2585tl_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tl.values = true := by
  decide +kernel
theorem c2585tr_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585tr.values = true := by
  decide +kernel
theorem c2585t_closed : every (GhostNGram.checkLocal c2585M c2585S 1) c2585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2585tl c2585tr (by decide +kernel) c2585tl_closed c2585tr_closed
noncomputable def c2585 : VerifiedNonhalting4 := ⟨c2585M,
  GhostNGram.check_neverHalts c2585M c2585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2585t_closed)⟩
noncomputable def c2586M : Machine 4 := unpackMachine4 6274076677
noncomputable def c2586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c8c3d33f7cfdf0c40f100c3c3030f30f1
noncomputable def c2586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0cfc3c8033003f0cf
noncomputable def c2586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2586tl c2586tr
noncomputable def c2586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2586t⟩
theorem c2586tl_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tl.values = true := by
  decide +kernel
theorem c2586tr_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586tr.values = true := by
  decide +kernel
theorem c2586t_closed : every (GhostNGram.checkLocal c2586M c2586S 1) c2586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2586tl c2586tr (by decide +kernel) c2586tl_closed c2586tr_closed
noncomputable def c2586 : VerifiedNonhalting4 := ⟨c2586M,
  GhostNGram.check_neverHalts c2586M c2586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2586t_closed)⟩
noncomputable def c2587M : Machine 4 := unpackMachine4 7682076677
noncomputable def c2587tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13fcf3ff3cfc0c40f3c000c3f0300c0f03f3c
noncomputable def c2587tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3c33cf3cf3cf3f2fc3f4f0320cfcbf3f2
noncomputable def c2587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2587tl c2587tr
noncomputable def c2587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2587t⟩
theorem c2587tl_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587tl.values = true := by
  decide +kernel
theorem c2587tr_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587tr.values = true := by
  decide +kernel
theorem c2587t_closed : every (GhostNGram.checkLocal c2587M c2587S 2) c2587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2587tl c2587tr (by decide +kernel) c2587tl_closed c2587tr_closed
noncomputable def c2587 : VerifiedNonhalting4 := ⟨c2587M,
  GhostNGram.check_neverHalts c2587M c2587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2587t_closed)⟩
noncomputable def c2588M : Machine 4 := unpackMachine4 9346076677
noncomputable def c2588tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03100cc4303c0ccf03f3c03cc030f0000c3f03000cc03cf0
noncomputable def c2588tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3d3c3f40f3d0fcf4ff3d0ccf4f33d033c7f03d00cf7f33d
noncomputable def c2588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2588tll c2588tlr
noncomputable def c2588trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcc303f0cfcf23cfc8fff2ffff4f032ff3f403fdfcff4f0f2
noncomputable def c2588trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3cf3cffcf3cffcf3f33ffccffc33c0ccf0f33c33cf
noncomputable def c2588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61647) c2588trl c2588trr
noncomputable def c2588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c2588tl c2588tr
noncomputable def c2588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c2588t⟩
theorem c2588tll_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588tll.values = true := by
  decide +kernel
theorem c2588tlr_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588tlr.values = true := by
  decide +kernel
theorem c2588tl_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2588tll c2588tlr (by decide +kernel) c2588tll_closed c2588tlr_closed
theorem c2588trl_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588trl.values = true := by
  decide +kernel
theorem c2588trr_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588trr.values = true := by
  decide +kernel
theorem c2588tr_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61647) c2588trl c2588trr (by decide +kernel) c2588trl_closed c2588trr_closed
theorem c2588t_closed : every (GhostNGram.checkLocal c2588M c2588S 2) c2588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c2588tl c2588tr (by decide +kernel) c2588tl_closed c2588tr_closed
noncomputable def c2588 : VerifiedNonhalting4 := ⟨c2588M,
  GhostNGram.check_neverHalts c2588M c2588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2588t_closed)⟩
noncomputable def c2589M : Machine 4 := unpackMachine4 10114076677
noncomputable def c2589tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cc4303cfc0c403310f3c033f0000c3f0300c3c03ff0
noncomputable def c2589tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd0fcf4ff3dffcf7f33d00cf4333d3ccf40f3d
noncomputable def c2589tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2589tll c2589tlr
noncomputable def c2589trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33ccf03200fc80ff20cff40ffdfc3f43cfd00ff43ffd
noncomputable def c2589trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfcf0cf3cf3cffcf3ffccf0333c3ccf3f33c03cf
noncomputable def c2589tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4083) c2589trl c2589trr
noncomputable def c2589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c2589tl c2589tr
noncomputable def c2589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xfcf0c0), c2589t⟩
theorem c2589tll_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tll.values = true := by
  decide +kernel
theorem c2589tlr_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tlr.values = true := by
  decide +kernel
theorem c2589tl_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2589tll c2589tlr (by decide +kernel) c2589tll_closed c2589tlr_closed
theorem c2589trl_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589trl.values = true := by
  decide +kernel
theorem c2589trr_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589trr.values = true := by
  decide +kernel
theorem c2589tr_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4083) c2589trl c2589trr (by decide +kernel) c2589trl_closed c2589trr_closed
theorem c2589t_closed : every (GhostNGram.checkLocal c2589M c2589S 2) c2589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c2589tl c2589tr (by decide +kernel) c2589tl_closed c2589tr_closed
noncomputable def c2589 : VerifiedNonhalting4 := ⟨c2589M,
  GhostNGram.check_neverHalts c2589M c2589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2589t_closed)⟩
noncomputable def c2590M : Machine 4 := unpackMachine4 10245276677
noncomputable def c2590tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3cc3f33f0c0f0c3c03c30f000c3030f0c03f0
noncomputable def c2590tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f1cfc70f133c7cf1fff3c31f3f33fc3ff00f1
noncomputable def c2590tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2590tll c2590tlr
noncomputable def c2590trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ef03b3323ccbf3230cbc32ffc4cfdf3f4332
noncomputable def c2590trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3ffce0f3f3cf333bccecc38f0efc38fce
noncomputable def c2590tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2590trl c2590trr
noncomputable def c2590t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2590tl c2590tr
noncomputable def c2590S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2590t⟩
theorem c2590tll_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tll.values = true := by
  decide +kernel
theorem c2590tlr_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tlr.values = true := by
  decide +kernel
theorem c2590tl_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2590tll c2590tlr (by decide +kernel) c2590tll_closed c2590tlr_closed
theorem c2590trl_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590trl.values = true := by
  decide +kernel
theorem c2590trr_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590trr.values = true := by
  decide +kernel
theorem c2590tr_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2590trl c2590trr (by decide +kernel) c2590trl_closed c2590trr_closed
theorem c2590t_closed : every (GhostNGram.checkLocal c2590M c2590S 1) c2590t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2590tl c2590tr (by decide +kernel) c2590tl_closed c2590tr_closed
noncomputable def c2590 : VerifiedNonhalting4 := ⟨c2590M,
  GhostNGram.check_neverHalts c2590M c2590S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2590t_closed)⟩
noncomputable def c2591M : Machine 4 := unpackMachine4 10251676677
noncomputable def c2591tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7cf1f0c40f1c3c7cfcfff0c3c00c3c30f0f0c31
noncomputable def c2591tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33323ccb032f0c8332f3f4ffdffc4c3d33f4032
noncomputable def c2591tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2591tll c2591tlr
noncomputable def c2591trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0efc3bc0e0c3b30ecfc800e03cb0f20fcb00e
noncomputable def c2591trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cfcf3bfcec33bcce0f380cf
noncomputable def c2591tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 206) c2591trl c2591trr
noncomputable def c2591t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16178) c2591tl c2591tr
noncomputable def c2591S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2591t⟩
theorem c2591tll_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tll.values = true := by
  decide +kernel
theorem c2591tlr_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tlr.values = true := by
  decide +kernel
theorem c2591tl_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2591tll c2591tlr (by decide +kernel) c2591tll_closed c2591tlr_closed
theorem c2591trl_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591trl.values = true := by
  decide +kernel
theorem c2591trr_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591trr.values = true := by
  decide +kernel
theorem c2591tr_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 206) c2591trl c2591trr (by decide +kernel) c2591trl_closed c2591trr_closed
theorem c2591t_closed : every (GhostNGram.checkLocal c2591M c2591S 1) c2591t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16178) c2591tl c2591tr (by decide +kernel) c2591tl_closed c2591tr_closed
noncomputable def c2591 : VerifiedNonhalting4 := ⟨c2591M,
  GhostNGram.check_neverHalts c2591M c2591S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2591t_closed)⟩
noncomputable def c2592M : Machine 4 := unpackMachine4 10261276677
noncomputable def c2592tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf0c3cf0f0f3cf3c3ff000c3c30fcc003c
noncomputable def c2592tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4ff1ffc7c3d03c4cf1fff3c31fcc7cf1
noncomputable def c2592tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2592tll c2592tlr
noncomputable def c2592trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc8f32fccbcf230cbc32f3f4ffdfff4332
noncomputable def c2592trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcff33bfce0c38f0efc38ccf
noncomputable def c2592tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2592trl c2592trr
noncomputable def c2592t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2592tl c2592tr
noncomputable def c2592S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2592t⟩
theorem c2592tll_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tll.values = true := by
  decide +kernel
theorem c2592tlr_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tlr.values = true := by
  decide +kernel
theorem c2592tl_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2592tll c2592tlr (by decide +kernel) c2592tll_closed c2592tlr_closed
theorem c2592trl_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592trl.values = true := by
  decide +kernel
theorem c2592trr_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592trr.values = true := by
  decide +kernel
theorem c2592tr_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2592trl c2592trr (by decide +kernel) c2592trl_closed c2592trr_closed
theorem c2592t_closed : every (GhostNGram.checkLocal c2592M c2592S 1) c2592t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2592tl c2592tr (by decide +kernel) c2592tl_closed c2592tr_closed
noncomputable def c2592 : VerifiedNonhalting4 := ⟨c2592M,
  GhostNGram.check_neverHalts c2592M c2592S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2592t_closed)⟩
noncomputable def c2593M : Machine 4 := unpackMachine4 10267676677
noncomputable def c2593tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcfff3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c2593tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf4ff1ffc7c3d03c4cf1f0c4f31fcc7cf1
noncomputable def c2593tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c2593tll c2593tlr
noncomputable def c2593trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xe303bf32f3cbff200cbc32f3f4ffdfff4332
noncomputable def c2593trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcff33bfce0c38f0efc38ccf
noncomputable def c2593tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2593trl c2593trr
noncomputable def c2593t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2593tl c2593tr
noncomputable def c2593S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2593t⟩
theorem c2593tll_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tll.values = true := by
  decide +kernel
theorem c2593tlr_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tlr.values = true := by
  decide +kernel
theorem c2593tl_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c2593tll c2593tlr (by decide +kernel) c2593tll_closed c2593tlr_closed
theorem c2593trl_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593trl.values = true := by
  decide +kernel
theorem c2593trr_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593trr.values = true := by
  decide +kernel
theorem c2593tr_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2593trl c2593trr (by decide +kernel) c2593trl_closed c2593trr_closed
theorem c2593t_closed : every (GhostNGram.checkLocal c2593M c2593S 1) c2593t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2593tl c2593tr (by decide +kernel) c2593tl_closed c2593tr_closed
noncomputable def c2593 : VerifiedNonhalting4 := ⟨c2593M,
  GhostNGram.check_neverHalts c2593M c2593S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2593t_closed)⟩
noncomputable def c2594M : Machine 4 := unpackMachine4 10270876677
noncomputable def c2594tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1fb853b72007ec71bbc401fae53b72007e8e38db0000000006012728000180000a000123007ea9dbbc4
noncomputable def c2594tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xf1c6e3d4003a9d2ee1000ea76e3d4003bb71ee10000000ca04a938003895000f1c33b44003e371ee1
noncomputable def c2594tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 726788997761) c2594tll c2594tlr
noncomputable def c2594tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x1fb1c29d7c00029d2c1f01faa729d7c0003b71c1f00011c3285c0548071c1f00018dc707c003b94e9763f6f85395b8fdb8e3856e000a38e189800061943820001b8e0e080003a583823f6ee5395b8003e14e976
noncomputable def c2594t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22682796930) c2594tl c2594tr
noncomputable def c2594S : GhostNGram.Certificate 4 := ⟨(unpackWindows 14 3 5 0x238da9db1c70a74b1b8bb7100e38539ca7470c8e14a7280018000), (unpackWindows 6 3 5 0x7e80a92a4e001c0028000), c2594t⟩
theorem c2594tll_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tll.values = true := by
  decide +kernel
theorem c2594tlr_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tlr.values = true := by
  decide +kernel
theorem c2594tl_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 726788997761) c2594tll c2594tlr (by decide +kernel) c2594tll_closed c2594tlr_closed
theorem c2594tr_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594tr.values = true := by
  decide +kernel
theorem c2594t_closed : every (GhostNGram.checkLocal c2594M c2594S 2) c2594t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22682796930) c2594tl c2594tr (by decide +kernel) c2594tl_closed c2594tr_closed
noncomputable def c2594 : VerifiedNonhalting4 := ⟨c2594M,
  GhostNGram.check_neverHalts c2594M c2594S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2594t_closed)⟩
noncomputable def c2595M : Machine 4 := unpackMachine4 10277276677
noncomputable def c2595tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x2d72c00035db215cb0000d7440053400d17d8215dd6df6df380074db7db7ce0b5dd6df6df382d72c00035d10b5dd45f6df388577400db7ce001d345f6df3800014000024300000000003002471400000c00b5cb000003002d77400db7ce215dd45f6df38
noncomputable def c2595tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x1d17db854400050d17db350001df6df6d3452470000d1151491c0000140400000000c5015cb5c00036cb615cb7db7d76c0078436df5db0b5cb7db7d76c2d72c36df5db0b5cb0d17d76c8572c345f5db001e10d17d76c8572c36df5db001e17db7d76c
noncomputable def c2595tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 586911576020844) c2595tll c2595tlr
noncomputable def c2595trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x5cb5c00d12df972d77db39d2e1e15df6ce74b972d70db39d2e5cb5c00002c3800050d160d261e15c36ce74b800007db507021e15df6df6dd40149000007021e15c36df6dd4000745f6e1610001db7db858572d70db7db755cb5df6df6dd400007db60702
noncomputable def c2595trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 15 0x1e16df6ce5f2d72db7db397e15cb6df6ce5f2d72c00db397c01490034581f00001b7db607e15cb0036ce5f0001df6ce4e1972d76df6cb7e1e15db7db2df972d745f6cb7e5cb5c00db2df878570036cb7e1e15d17db2df8000045f6d417
noncomputable def c2595tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 132315060915070) c2595trl c2595trr
noncomputable def c2595t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 31909667153) c2595tl c2595tr
noncomputable def c2595S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 6 0x1f6df0db7c345f6df6d17db0036c00d10000c0000), (unpackWindows 10 3 6 0x78478575cb5e15cb2d72c01491491c0007000140000), c2595t⟩
theorem c2595tll_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tll.values = true := by
  decide +kernel
theorem c2595tlr_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tlr.values = true := by
  decide +kernel
theorem c2595tl_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 586911576020844) c2595tll c2595tlr (by decide +kernel) c2595tll_closed c2595tlr_closed
theorem c2595trl_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595trl.values = true := by
  decide +kernel
theorem c2595trr_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595trr.values = true := by
  decide +kernel
theorem c2595tr_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 132315060915070) c2595trl c2595trr (by decide +kernel) c2595trl_closed c2595trr_closed
theorem c2595t_closed : every (GhostNGram.checkLocal c2595M c2595S 2) c2595t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 31909667153) c2595tl c2595tr (by decide +kernel) c2595tl_closed c2595tr_closed
noncomputable def c2595 : VerifiedNonhalting4 := ⟨c2595M,
  GhostNGram.check_neverHalts c2595M c2595S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2595t_closed)⟩
noncomputable def c2596M : Machine 4 := unpackMachine4 10280476677
noncomputable def c2596tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f4cfd3fc4cf1f3c7ff1f0c7cfcfff0c3c00c3c30f0f00f1
noncomputable def c2596tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcff33fffe333c3cffcf833e3cf8332fff7c32f0fbcfe
noncomputable def c2596t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2596tl c2596tr
noncomputable def c2596S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2596t⟩
theorem c2596tl_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596tl.values = true := by
  decide +kernel
theorem c2596tr_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596tr.values = true := by
  decide +kernel
theorem c2596t_closed : every (GhostNGram.checkLocal c2596M c2596S 1) c2596t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2596tl c2596tr (by decide +kernel) c2596tl_closed c2596tr_closed
noncomputable def c2596 : VerifiedNonhalting4 := ⟨c2596M,
  GhostNGram.check_neverHalts c2596M c2596S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2596t_closed)⟩
noncomputable def c2597M : Machine 4 := unpackMachine4 10283676677
noncomputable def c2597tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c32f3f7ffdf0f4cf13fc4cfdf0c7cfcfff0c3c00c3c30f0f00f1
noncomputable def c2597tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fcfefffbccf3cfbc3e0cf8ff233cbcf2ffcbf3e
noncomputable def c2597t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 818) c2597tl c2597tr
noncomputable def c2597S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2597t⟩
theorem c2597tl_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597tl.values = true := by
  decide +kernel
theorem c2597tr_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597tr.values = true := by
  decide +kernel
theorem c2597t_closed : every (GhostNGram.checkLocal c2597M c2597S 1) c2597t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 818) c2597tl c2597tr (by decide +kernel) c2597tl_closed c2597tr_closed
noncomputable def c2597 : VerifiedNonhalting4 := ⟨c2597M,
  GhostNGram.check_neverHalts c2597M c2597S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2597t_closed)⟩
noncomputable def c2598M : Machine 4 := unpackMachine4 10293276677
noncomputable def c2598tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f3c03f0c3cf0f0f3c03c3cf000c3c30fcc3ff0
noncomputable def c2598tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc4cf1f3c43f1f0c7f31f3f0ffcfff00f1
noncomputable def c2598tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c2598tll c2598tlr
noncomputable def c2598trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff230f8332fccbcf23ff7ffdfcf4cfdf3f7c32
noncomputable def c2598trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcff3fbffe0cf8f3efcf8ccf
noncomputable def c2598tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2598trl c2598trr
noncomputable def c2598t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2598tl c2598tr
noncomputable def c2598S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2598t⟩
theorem c2598tll_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tll.values = true := by
  decide +kernel
theorem c2598tlr_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tlr.values = true := by
  decide +kernel
theorem c2598tl_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c2598tll c2598tlr (by decide +kernel) c2598tll_closed c2598tlr_closed
theorem c2598trl_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598trl.values = true := by
  decide +kernel
theorem c2598trr_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598trr.values = true := by
  decide +kernel
theorem c2598tr_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2598trl c2598trr (by decide +kernel) c2598trl_closed c2598trr_closed
theorem c2598t_closed : every (GhostNGram.checkLocal c2598M c2598S 1) c2598t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2598tl c2598tr (by decide +kernel) c2598tl_closed c2598tr_closed
noncomputable def c2598 : VerifiedNonhalting4 := ⟨c2598M,
  GhostNGram.check_neverHalts c2598M c2598S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2598t_closed)⟩
noncomputable def c2599M : Machine 4 := unpackMachine4 10299676677
noncomputable def c2599tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff3c313cf3f3cf3f3ff030f3f3000c3c30f3c3c3c
noncomputable def c2599tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7c3d3cf7f3d3fc7ff103c4cf1f3c4c3d
noncomputable def c2599tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16177) c2599tll c2599tlr
noncomputable def c2599trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cfbf3effcbc3e0cf80f2f3c8332fff7c32fcc83f2
noncomputable def c2599trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cccff33c3cf3ffbffe33fbcfe0ff80cf
noncomputable def c2599tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2599trl c2599trr
noncomputable def c2599t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2599tl c2599tr
noncomputable def c2599S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2599t⟩
theorem c2599tll_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tll.values = true := by
  decide +kernel
theorem c2599tlr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tlr.values = true := by
  decide +kernel
theorem c2599tl_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16177) c2599tll c2599tlr (by decide +kernel) c2599tll_closed c2599tlr_closed
theorem c2599trl_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599trl.values = true := by
  decide +kernel
theorem c2599trr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599trr.values = true := by
  decide +kernel
theorem c2599tr_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2599trl c2599trr (by decide +kernel) c2599trl_closed c2599trr_closed
theorem c2599t_closed : every (GhostNGram.checkLocal c2599M c2599S 1) c2599t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2599tl c2599tr (by decide +kernel) c2599tl_closed c2599tr_closed
noncomputable def c2599 : VerifiedNonhalting4 := ⟨c2599M,
  GhostNGram.check_neverHalts c2599M c2599S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2599t_closed)⟩
noncomputable def c2600M : Machine 4 := unpackMachine4 11650076677
noncomputable def c2600tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x43e8cdc10000000ca04ab38003795002cfa666f408d8df4cb0000000006016728000180000a0001630ab38000281
noncomputable def c2600tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x14cced6c000532fb23000a37d18bc0003e8c8170010fa65fb405580003820001464100c055806fa1f
noncomputable def c2600t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3018430925) c2600tl c2600tr
noncomputable def c2600S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x1f4c8df400defa300018000), (unpackWindows 5 3 5 0xab0010559c0028000), c2600t⟩
theorem c2600tl_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600tl.values = true := by
  decide +kernel
theorem c2600tr_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600tr.values = true := by
  decide +kernel
theorem c2600t_closed : every (GhostNGram.checkLocal c2600M c2600S 2) c2600t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3018430925) c2600tl c2600tr (by decide +kernel) c2600tl_closed c2600tr_closed
noncomputable def c2600 : VerifiedNonhalting4 := ⟨c2600M,
  GhostNGram.check_neverHalts c2600M c2600S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2600t_closed)⟩
noncomputable def c2601M : Machine 4 := unpackMachine4 11714076677
noncomputable def c2601tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x16e8df99cd023a37e5fb4ab38003795023a37d36c416e8df99bd477601bf340ab38000281000000006016728000180000a00016300000003281
noncomputable def c2601tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x43f2fa77002cfcce9dc00065f4b23000a37d18bc0006674b5b0001464100c0003e8c8170010fa33b0800b3f2fed2002cfccfb48055806fa1f
noncomputable def c2601t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22951232386) c2601tl c2601tr
noncomputable def c2601S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1bf237d1f99bf2f00defa300018000), (unpackWindows 7 3 5 0x47400b00ab0010559c0028000), c2601t⟩
theorem c2601tl_closed : every (GhostNGram.checkLocal c2601M c2601S 2) c2601tl.values = true := by
  decide +kernel
theorem c2601tr_closed : every (GhostNGram.checkLocal c2601M c2601S 2) c2601tr.values = true := by
  decide +kernel
theorem c2601t_closed : every (GhostNGram.checkLocal c2601M c2601S 2) c2601t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22951232386) c2601tl c2601tr (by decide +kernel) c2601tl_closed c2601tr_closed
noncomputable def c2601 : VerifiedNonhalting4 := ⟨c2601M,
  GhostNGram.check_neverHalts c2601M c2601S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2601t_closed)⟩
noncomputable def c2602M : Machine 4 := unpackMachine4 11906076677
noncomputable def c2602tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1040ca0575cddf2bb02ace0000a040000003281000a0001630002b20858c0000000060167280001800000c82060175c8df2bb0
noncomputable def c2602tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1572bbe55c055806f91f000a37c98bc002ddf262f01572642a8800049904032aeaf933304ababe577e501560000e080003e4c817
noncomputable def c2602t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 735378945941) c2602tl c2602tr
noncomputable def c2602S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x1f2bddf21be52642577806f7c98c8200018000), (unpackWindows 5 3 5 0x15750156559c0028000), c2602t⟩
theorem c2602tl_closed : every (GhostNGram.checkLocal c2602M c2602S 2) c2602tl.values = true := by
  decide +kernel
theorem c2602tr_closed : every (GhostNGram.checkLocal c2602M c2602S 2) c2602tr.values = true := by
  decide +kernel
theorem c2602t_closed : every (GhostNGram.checkLocal c2602M c2602S 2) c2602t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 735378945941) c2602tl c2602tr (by decide +kernel) c2602tl_closed c2602tr_closed
noncomputable def c2602 : VerifiedNonhalting4 := ⟨c2602M,
  GhostNGram.check_neverHalts c2602M c2602S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2602t_closed)⟩
noncomputable def c2603M : Machine 4 := unpackMachine4 12034076677
noncomputable def c2603tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x38df2aa1000f77caa84ab380037952ace0000a040000003281000f2642a8407a806fbc801eacbbef20002800058c00000000601672800018001eaf932f0007abeefbc8
noncomputable def c2603tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xfbbe47c0028df262f0000f93205c055806f91f0000cbbe47c0003e483820001264100c0558000382000e37ddf54003ddf77d50000c820e080005df2403
noncomputable def c2603t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1016690645) c2603tl c2603tr
noncomputable def c2603S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xbbee37de4cbddf21be52641f77b2ef00def9300018000), (unpackWindows 5 3 5 0xab2ace001c0028000), c2603t⟩
theorem c2603tl_closed : every (GhostNGram.checkLocal c2603M c2603S 2) c2603tl.values = true := by
  decide +kernel
theorem c2603tr_closed : every (GhostNGram.checkLocal c2603M c2603S 2) c2603tr.values = true := by
  decide +kernel
theorem c2603t_closed : every (GhostNGram.checkLocal c2603M c2603S 2) c2603t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1016690645) c2603tl c2603tr (by decide +kernel) c2603tl_closed c2603tr_closed
noncomputable def c2603 : VerifiedNonhalting4 := ⟨c2603M,
  GhostNGram.check_neverHalts c2603M c2603S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2603t_closed)⟩
noncomputable def c2604M : Machine 4 := unpackMachine4 12610076677
noncomputable def c2604tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xab380037952d7637cb2c4ab380002810000000ca040003209281000b2642a92bbc806fbc8000000006016728000180000a0001632bbcbeefbc8
noncomputable def c2604tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16afbbe5bc055806f91f000a37c98bc002ddf2657016af93370800049904832d7637ddf94b5dddf77e501560000e080003e4c817
noncomputable def c2604t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 781111471281) c2604tl c2604tr
noncomputable def c2604S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2efb8df7bbe437ca4c83eef00def9300018000), (unpackWindows 6 3 5 0xb5d80b50156559c0028000), c2604t⟩
theorem c2604tl_closed : every (GhostNGram.checkLocal c2604M c2604S 2) c2604tl.values = true := by
  decide +kernel
theorem c2604tr_closed : every (GhostNGram.checkLocal c2604M c2604S 2) c2604tr.values = true := by
  decide +kernel
theorem c2604t_closed : every (GhostNGram.checkLocal c2604M c2604S 2) c2604t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 781111471281) c2604tl c2604tr (by decide +kernel) c2604tl_closed c2604tr_closed
noncomputable def c2604 : VerifiedNonhalting4 := ⟨c2604M,
  GhostNGram.check_neverHalts c2604M c2604S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2604t_closed)⟩
noncomputable def c2605M : Machine 4 := unpackMachine4 12674076677
noncomputable def c2605tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1560000e08003c990aa5000f0acaa94003cab2aa52ace0000a040000003281000000006016728000180000a0001630ab38003795
noncomputable def c2605tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x28df262f015601be47c000321591f0001595647c0004ab248300015924e08000499048300010ac920c0003e4c817
noncomputable def c2605t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52466562) c2605tl c2605tr
noncomputable def c2605S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x2b2ab21595650ac86f9499000def9300018000), (unpackWindows 4 3 5 0x156559c0028000), c2605t⟩
theorem c2605tl_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605tl.values = true := by
  decide +kernel
theorem c2605tr_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605tr.values = true := by
  decide +kernel
theorem c2605t_closed : every (GhostNGram.checkLocal c2605M c2605S 2) c2605t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52466562) c2605tl c2605tr (by decide +kernel) c2605tl_closed c2605tr_closed
noncomputable def c2605 : VerifiedNonhalting4 := ⟨c2605M,
  GhostNGram.check_neverHalts c2605M c2605S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2605t_closed)⟩
noncomputable def c2606M : Machine 4 := unpackMachine4 14085276677
noncomputable def c2606tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c4c3c00c3030f0c3c3c
noncomputable def c2606tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3fffc32f3c4cfdf3f7c0e
noncomputable def c2606t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c2606tl c2606tr
noncomputable def c2606S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2606t⟩
theorem c2606tl_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tl.values = true := by
  decide +kernel
theorem c2606tr_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606tr.values = true := by
  decide +kernel
theorem c2606t_closed : every (GhostNGram.checkLocal c2606M c2606S 1) c2606t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c2606tl c2606tr (by decide +kernel) c2606tl_closed c2606tr_closed
noncomputable def c2606 : VerifiedNonhalting4 := ⟨c2606M,
  GhostNGram.check_neverHalts c2606M c2606S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2606t_closed)⟩
noncomputable def c2607M : Machine 4 := unpackMachine4 14091676677
noncomputable def c2607tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c4cfc00c3c3030f3cfc
noncomputable def c2607tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffc0ef3f7032f0c83ff
noncomputable def c2607t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2607tl c2607tr
noncomputable def c2607S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2607t⟩
theorem c2607tl_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tl.values = true := by
  decide +kernel
theorem c2607tr_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607tr.values = true := by
  decide +kernel
theorem c2607t_closed : every (GhostNGram.checkLocal c2607M c2607S 1) c2607t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2607tl c2607tr (by decide +kernel) c2607tl_closed c2607tr_closed
noncomputable def c2607 : VerifiedNonhalting4 := ⟨c2607M,
  GhostNGram.check_neverHalts c2607M c2607S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2607t_closed)⟩
noncomputable def c2608M : Machine 4 := unpackMachine4 14101276677
noncomputable def c2608t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff0c8cfdf3f7c0ef0c4cfcf3f0c3c00c3c30f0f00f1
noncomputable def c2608S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2608t⟩
theorem c2608t_closed : every (GhostNGram.checkLocal c2608M c2608S 1) c2608t.values = true := by
  decide +kernel
noncomputable def c2608 : VerifiedNonhalting4 := ⟨c2608M,
  GhostNGram.check_neverHalts c2608M c2608S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2608t_closed)⟩
noncomputable def c2609M : Machine 4 := unpackMachine4 14104476677
noncomputable def c2609tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3103c4c3df0f0cfc00c3c3030f3cfc
noncomputable def c2609tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff3f7c32f038cff
noncomputable def c2609t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2609tl c2609tr
noncomputable def c2609S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2609t⟩
theorem c2609tl_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tl.values = true := by
  decide +kernel
theorem c2609tr_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609tr.values = true := by
  decide +kernel
theorem c2609t_closed : every (GhostNGram.checkLocal c2609M c2609S 1) c2609t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2609tl c2609tr (by decide +kernel) c2609tl_closed c2609tr_closed
noncomputable def c2609 : VerifiedNonhalting4 := ⟨c2609M,
  GhostNGram.check_neverHalts c2609M c2609S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2609t_closed)⟩
noncomputable def c2610M : Machine 4 := unpackMachine4 14107676677
noncomputable def c2610tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd30c7c3103c4cfc00c3c3030f3cfc
noncomputable def c2610tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffcc0e00cbc32003bc0e
noncomputable def c2610t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2610tl c2610tr
noncomputable def c2610S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2610t⟩
theorem c2610tl_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tl.values = true := by
  decide +kernel
theorem c2610tr_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610tr.values = true := by
  decide +kernel
theorem c2610t_closed : every (GhostNGram.checkLocal c2610M c2610S 1) c2610t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2610tl c2610tr (by decide +kernel) c2610tl_closed c2610tr_closed
noncomputable def c2610 : VerifiedNonhalting4 := ⟨c2610M,
  GhostNGram.check_neverHalts c2610M c2610S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2610t_closed)⟩
noncomputable def c2611M : Machine 4 := unpackMachine4 14110876677
noncomputable def c2611t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffcc3ff0cbc0ef0fccfdf0c40f133f0030f0c0c3cf3f3cfd
noncomputable def c2611S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2611t⟩
theorem c2611t_closed : every (GhostNGram.checkLocal c2611M c2611S 1) c2611t.values = true := by
  decide +kernel
noncomputable def c2611 : VerifiedNonhalting4 := ⟨c2611M,
  GhostNGram.check_neverHalts c2611M c2611S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2611t_closed)⟩
noncomputable def c2612M : Machine 4 := unpackMachine4 14117276677
noncomputable def c2612t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fbcfdf0c83ff03c7cfcf0c4c3c00c3c3033f0cfd
noncomputable def c2612S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2612t⟩
theorem c2612t_closed : every (GhostNGram.checkLocal c2612M c2612S 1) c2612t.values = true := by
  decide +kernel
noncomputable def c2612 : VerifiedNonhalting4 := ⟨c2612M,
  GhostNGram.check_neverHalts c2612M c2612S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2612t_closed)⟩
noncomputable def c2613M : Machine 4 := unpackMachine4 14120476677
noncomputable def c2613t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fbcfdf0c83ff03c7cfcf0c4c3c00c3c3033f0cfd
noncomputable def c2613S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2613t⟩
theorem c2613t_closed : every (GhostNGram.checkLocal c2613M c2613S 1) c2613t.values = true := by
  decide +kernel
noncomputable def c2613 : VerifiedNonhalting4 := ⟨c2613M,
  GhostNGram.check_neverHalts c2613M c2613S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2613t_closed)⟩
noncomputable def c2614M : Machine 4 := unpackMachine4 14123676677
noncomputable def c2614t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fbcfdf0c83ff03c7cfcf0c4c3c00c3c3033f0cfd
noncomputable def c2614S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2614t⟩
theorem c2614t_closed : every (GhostNGram.checkLocal c2614M c2614S 1) c2614t.values = true := by
  decide +kernel
noncomputable def c2614 : VerifiedNonhalting4 := ⟨c2614M,
  GhostNGram.check_neverHalts c2614M c2614S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2614t_closed)⟩
noncomputable def c2615M : Machine 4 := unpackMachine4 14133276677
noncomputable def c2615t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fbcfdf0c83ff03c7cfcf0c4c3c00c3c3033f0cfd
noncomputable def c2615S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2615t⟩
theorem c2615t_closed : every (GhostNGram.checkLocal c2615M c2615S 1) c2615t.values = true := by
  decide +kernel
noncomputable def c2615 : VerifiedNonhalting4 := ⟨c2615M,
  GhostNGram.check_neverHalts c2615M c2615S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2615t_closed)⟩
noncomputable def c2616M : Machine 4 := unpackMachine4 14136476677
noncomputable def c2616t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0fbcfdf0c83ff03c7cfcf0c4c3c00c3c3033f0cfd
noncomputable def c2616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2616t⟩
theorem c2616t_closed : every (GhostNGram.checkLocal c2616M c2616S 1) c2616t.values = true := by
  decide +kernel
noncomputable def c2616 : VerifiedNonhalting4 := ⟨c2616M,
  GhostNGram.check_neverHalts c2616M c2616S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2616t_closed)⟩
noncomputable def c2617M : Machine 4 := unpackMachine4 14139676677
noncomputable def c2617tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f7ffcf0c40f133f3cfc00c3c3030f0ffc
noncomputable def c2617tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffcffefff83ff33fbcfef0c83f2f0f83fe
noncomputable def c2617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c2617tl c2617tr
noncomputable def c2617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2617t⟩
theorem c2617tl_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tl.values = true := by
  decide +kernel
theorem c2617tr_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617tr.values = true := by
  decide +kernel
theorem c2617t_closed : every (GhostNGram.checkLocal c2617M c2617S 1) c2617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c2617tl c2617tr (by decide +kernel) c2617tl_closed c2617tr_closed
noncomputable def c2617 : VerifiedNonhalting4 := ⟨c2617M,
  GhostNGram.check_neverHalts c2617M c2617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2617t_closed)⟩
noncomputable def c2618M : Machine 4 := unpackMachine4 14142876677
noncomputable def c2618tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7cfcf0c7c3c00c3c3030f0cfc
noncomputable def c2618tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff3f7c32f0fbcff
noncomputable def c2618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2618tl c2618tr
noncomputable def c2618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2618t⟩
theorem c2618tl_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618tl.values = true := by
  decide +kernel
theorem c2618tr_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618tr.values = true := by
  decide +kernel
theorem c2618t_closed : every (GhostNGram.checkLocal c2618M c2618S 1) c2618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2618tl c2618tr (by decide +kernel) c2618tl_closed c2618tr_closed
noncomputable def c2618 : VerifiedNonhalting4 := ⟨c2618M,
  GhostNGram.check_neverHalts c2618M c2618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2618t_closed)⟩
noncomputable def c2619M : Machine 4 := unpackMachine4 15362076677
noncomputable def c2619t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffcfdf0c83fff0c40f100c3c3030f0cfd
noncomputable def c2619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2619t⟩
theorem c2619t_closed : every (GhostNGram.checkLocal c2619M c2619S 1) c2619t.values = true := by
  decide +kernel
noncomputable def c2619 : VerifiedNonhalting4 := ⟨c2619M,
  GhostNGram.check_neverHalts c2619M c2619S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2619t_closed)⟩
noncomputable def c2620M : Machine 4 := unpackMachine4 16645276677
noncomputable def c2620tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1c3c4c3c00c3c30c0f3c31
noncomputable def c2620tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fffcce30cbc3233383ff
noncomputable def c2620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c2620tl c2620tr
noncomputable def c2620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2620t⟩
theorem c2620tl_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tl.values = true := by
  decide +kernel
theorem c2620tr_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620tr.values = true := by
  decide +kernel
theorem c2620t_closed : every (GhostNGram.checkLocal c2620M c2620S 1) c2620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c2620tl c2620tr (by decide +kernel) c2620tl_closed c2620tr_closed
noncomputable def c2620 : VerifiedNonhalting4 := ⟨c2620M,
  GhostNGram.check_neverHalts c2620M c2620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2620t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part151
