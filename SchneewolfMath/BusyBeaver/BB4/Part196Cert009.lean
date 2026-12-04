import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part196
noncomputable def c748M : Machine 4 := unpackMachine4 3288671217
noncomputable def c748tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0cc40331c0cc4c331f00c43031000c0f030300c73031
noncomputable def c748tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30037c0f1333c7ccf1003c700f1cccc4f331fccc4c0f1
noncomputable def c748tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13105) c748tlll c748tllr
noncomputable def c748tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc334f30dfcc3430cdf0c34330d00c37030d30c37330d
noncomputable def c748tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c8f0f2fc3c80cf2f03c830f2003cb00f2303cb30f2
noncomputable def c748tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196658) c748tlrl c748tlrr
noncomputable def c748tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245773) c748tll c748tlr
noncomputable def c748trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcfcb03f230fcbc3f23f3cbfcf2f33c83cf2cf3c803f2
noncomputable def c748trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3333bc0ce0333b0cce0033b00ce3cfcbf3f230038c0ce
noncomputable def c748trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209906) c748trll c748trlr
noncomputable def c748trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3f300f3c03ff00fff33830330f33b3cce3f338300f
noncomputable def c748trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff33c3ccfcf33cfccfcc33cf0cf3cc3ff30f0c33ff0cf
noncomputable def c748trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209679) c748trrl c748trrr
noncomputable def c748tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249038) c748trl c748trr
noncomputable def c748t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52466) c748tl c748tr
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c748t⟩
theorem c748tlll_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlll.values = true := by
  decide +kernel
theorem c748tllr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tllr.values = true := by
  decide +kernel
theorem c748tll_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13105) c748tlll c748tllr (by decide +kernel) c748tlll_closed c748tllr_closed
theorem c748tlrl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlrl.values = true := by
  decide +kernel
theorem c748tlrr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlrr.values = true := by
  decide +kernel
theorem c748tlr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196658) c748tlrl c748tlrr (by decide +kernel) c748tlrl_closed c748tlrr_closed
theorem c748tl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245773) c748tll c748tlr (by decide +kernel) c748tll_closed c748tlr_closed
theorem c748trll_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trll.values = true := by
  decide +kernel
theorem c748trlr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trlr.values = true := by
  decide +kernel
theorem c748trl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209906) c748trll c748trlr (by decide +kernel) c748trll_closed c748trlr_closed
theorem c748trrl_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trrl.values = true := by
  decide +kernel
theorem c748trrr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trrr.values = true := by
  decide +kernel
theorem c748trr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209679) c748trrl c748trrr (by decide +kernel) c748trrl_closed c748trrr_closed
theorem c748tr_closed : every (GhostNGram.checkLocal c748M c748S 2) c748tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249038) c748trl c748trr (by decide +kernel) c748trl_closed c748trr_closed
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 2) c748t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52466) c748tl c748tr (by decide +kernel) c748tl_closed c748tr_closed
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 3291871217
noncomputable def c749tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323337ccd00cb0f100c3c3003c700d
noncomputable def c749tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cfc33333fff20fcb3f23fcb00e
noncomputable def c749t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c749tl c749tr
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c749t⟩
theorem c749tl_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tl.values = true := by
  decide +kernel
theorem c749tr_closed : every (GhostNGram.checkLocal c749M c749S 1) c749tr.values = true := by
  decide +kernel
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c749tl c749tr (by decide +kernel) c749tl_closed c749tr_closed
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 3295071217
noncomputable def c750tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc8ccdf3370f100c3c3003c700d
noncomputable def c750tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333f00ecfc8ff2ffc8c33
noncomputable def c750t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c750tl c750tr
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c750t⟩
theorem c750tl_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tl.values = true := by
  decide +kernel
theorem c750tr_closed : every (GhostNGram.checkLocal c750M c750S 1) c750tr.values = true := by
  decide +kernel
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c750tl c750tr (by decide +kernel) c750tl_closed c750tr_closed
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 3301471217
noncomputable def c751tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3340cdc334ccd03c70f100c0c30f0c300d
noncomputable def c751tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccfc0f8c33333fff20fcb3f23fc803e
noncomputable def c751t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c751tl c751tr
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c751t⟩
theorem c751tl_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tl.values = true := by
  decide +kernel
theorem c751tr_closed : every (GhostNGram.checkLocal c751M c751S 1) c751tr.values = true := by
  decide +kernel
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c751tl c751tr (by decide +kernel) c751tl_closed c751tr_closed
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 3304671217
noncomputable def c752tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc8c0d3337ccd03c70f100c3c3030c700d
noncomputable def c752tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33f0fe30ccccfffcb03e0fcb3f23fc80fe
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c752t⟩
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tl.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 1) c752tr.values = true := by
  decide +kernel
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 1) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 3307871217
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc323337ccd00cb0f100c3c3003c700d
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33fc33333f03ecfc8ff2ffc8c33
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 3311071217
noncomputable def c754t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333fff2cfc8ff2c0f80323337ccdc3c4030f0c00f1c0343f2
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c754t⟩
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  decide +kernel
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 3320671217
noncomputable def c755tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1f3c43f1cfc70f100c3c3003c4cf1
noncomputable def c755tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff373cd3f37ccdc0370cd33343cd
noncomputable def c755tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c755tll c755tlr
noncomputable def c755trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3fb03e03fbff20fcb3f23fc803e
noncomputable def c755trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fccf3f3cc33cff8ffefff8ccf
noncomputable def c755tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c755trl c755trr
noncomputable def c755t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 50) c755tl c755tr
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c755t⟩
theorem c755tll_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tll.values = true := by
  decide +kernel
theorem c755tlr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tlr.values = true := by
  decide +kernel
theorem c755tl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c755tll c755tlr (by decide +kernel) c755tll_closed c755tlr_closed
theorem c755trl_closed : every (GhostNGram.checkLocal c755M c755S 1) c755trl.values = true := by
  decide +kernel
theorem c755trr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755trr.values = true := by
  decide +kernel
theorem c755tr_closed : every (GhostNGram.checkLocal c755M c755S 1) c755tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c755trl c755trr (by decide +kernel) c755trl_closed c755trr_closed
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 50) c755tl c755tr (by decide +kernel) c755tl_closed c755tr_closed
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 3323871217
noncomputable def c756tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c8ccdf33403203c70f100c3c30c0c700d
noncomputable def c756tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf30cfc0f333fff20fcb3f23fcb03e
noncomputable def c756t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c756tl c756tr
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c756t⟩
theorem c756tl_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tl.values = true := by
  decide +kernel
theorem c756tr_closed : every (GhostNGram.checkLocal c756M c756S 1) c756tr.values = true := by
  decide +kernel
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c756tl c756tr (by decide +kernel) c756tl_closed c756tr_closed
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 3394271217
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf30ccff2ffcbc330fc8032f0cb0f100c00f1c0373f2
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 3458271217
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33cc333fcbff2f0cc0320fcb0f100c00f1c0373f2
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 3586271237
noncomputable def c759t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf30ccccf3fc83f2cfcbff2c0340f1c3c40cc00c000cc330032
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c759t⟩
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 1) c759t.values = true := by
  decide +kernel
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 3586271257
noncomputable def c760t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf30ccccf3fc83f2cfcbff2c0370f100370cc00c00cc03c4032
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c760t⟩
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 1) c760t.values = true := by
  decide +kernel
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 3586271297
noncomputable def c761tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb0f1c03403200c703100c00ccc3300f1
noncomputable def c761tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c00f303fc0f3fcbff2f3c83f2cfc8c33
noncomputable def c761t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c761tl c761tr
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c761t⟩
theorem c761tl_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tl.values = true := by
  decide +kernel
theorem c761tr_closed : every (GhostNGram.checkLocal c761M c761S 1) c761tr.values = true := by
  decide +kernel
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c761tl c761tr (by decide +kernel) c761tl_closed c761tr_closed
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 3586271357
noncomputable def c762tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300f130cc7c331003c40331000c000ccc03330331
noncomputable def c762tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cf2c33c8ccf2f33cb0032f03c4c00df00340cf2
noncomputable def c762tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c762tll c762tlr
noncomputable def c762trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f2f0fc833f2ccfcb03f23f3cbfcf200fc8c3f2
noncomputable def c762trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cf0c33f30cf3c33cf30f0c0cc330fccc3ff30f
noncomputable def c762tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c762trl c762trr
noncomputable def c762t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212210) c762tl c762tr
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c762t⟩
theorem c762tll_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tll.values = true := by
  decide +kernel
theorem c762tlr_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tlr.values = true := by
  decide +kernel
theorem c762tl_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c762tll c762tlr (by decide +kernel) c762tll_closed c762tlr_closed
theorem c762trl_closed : every (GhostNGram.checkLocal c762M c762S 2) c762trl.values = true := by
  decide +kernel
theorem c762trr_closed : every (GhostNGram.checkLocal c762M c762S 2) c762trr.values = true := by
  decide +kernel
theorem c762tr_closed : every (GhostNGram.checkLocal c762M c762S 2) c762tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c762trl c762trr (by decide +kernel) c762trl_closed c762trr_closed
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 2) c762t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212210) c762tl c762tr (by decide +kernel) c762tl_closed c762tr_closed
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 3586271457
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333cff20fcb3f2ffc8032c034c0d03c403003f30fcc3c7032
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 3586271497
noncomputable def c764tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c3c700d00cb03100c00fcc3f00f1
noncomputable def c764tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333fff20fcb3f23fc8c33
noncomputable def c764t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c764tl c764tr
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c764t⟩
theorem c764tl_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tl.values = true := by
  decide +kernel
theorem c764tr_closed : every (GhostNGram.checkLocal c764M c764S 1) c764tr.values = true := by
  decide +kernel
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c764tl c764tr (by decide +kernel) c764tl_closed c764tr_closed
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 3586271577
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccfffcb3f23fc8c3300cb0f1c0370fc00c00fc03c43f2
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 3653471217
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccf30ccccfffcb3f23fc800e00c80cdc3370f100c00f1c0343f2
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 3669471217
noncomputable def c767tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00c803f2f003400cdc0334c0f1f03c400f1000c30030c03c4c00d
noncomputable def c767tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3c33ff0cf0c0cc30cfcc33cf3f2fcfc833f230fcbc3f2ccfc8000e
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197618) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c767t⟩
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tl.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tr.values = true := by
  decide +kernel
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 2) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197618) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 3685471217
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc33333fff2cfc8ff200f803203370cdc3c403030c00f1c0343f2
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 3733471217
noncomputable def c769tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xca067960000281ce580000a0553a000028154d804c1ea00763ef07a8000000006000003ef018001d804c1ea15363ef07a8
noncomputable def c769tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x194e09536013053d54d8fbc14f4ec5000038262a6983eec4003de0fbb101d800014340763ef050d000e983eec58a9de0fbb1
noncomputable def c769tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 98579073) c769tll c769tlr
noncomputable def c769trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3b1507de13a6c500099c23b1507de70a6c541f79c254f200172ca79c8005cb23b14002607a6c5000981e000107de07b39c8005cb2
noncomputable def c769trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x62a7783d97c003de0361762a6000289d8a9a60f65f9e72000185f39c800061762a600173498a3800048354f2000185c0038003617
noncomputable def c769tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2664291072078) c769trl c769trr
noncomputable def c769t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 67523458) c769tl c769tr
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x41f77de004c2f07a60f0013780c0018000), (unpackWindows 10 3 5 0x339ccf3954f2c54d53600ec9b1476280038000), c769t⟩
theorem c769tll_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tll.values = true := by
  decide +kernel
theorem c769tlr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tlr.values = true := by
  decide +kernel
theorem c769tl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 98579073) c769tll c769tlr (by decide +kernel) c769tll_closed c769tlr_closed
theorem c769trl_closed : every (GhostNGram.checkLocal c769M c769S 2) c769trl.values = true := by
  decide +kernel
theorem c769trr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769trr.values = true := by
  decide +kernel
theorem c769tr_closed : every (GhostNGram.checkLocal c769M c769S 2) c769tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2664291072078) c769trl c769trr (by decide +kernel) c769trl_closed c769trr_closed
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 2) c769t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 67523458) c769tl c769tr (by decide +kernel) c769tl_closed c769tr_closed
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 3765471217
noncomputable def c770tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf59beac4076000050d01d8fac5434003a62fab101d8facdea00000003281000000006000003eb118001d804c5ea00005623281
noncomputable def c770tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xf588d85cec54df59c6628e000120c0038003617000117d62780004df589e00000194e0800044653823b140026278ec545f59c6
noncomputable def c770t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1014954460034) c770tl c770tr
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x137d62fabeb37d6204c6b37a62f0013588c0018000), (unpackWindows 4 3 5 0x1d876280038000), c770t⟩
theorem c770tl_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tl.values = true := by
  decide +kernel
theorem c770tr_closed : every (GhostNGram.checkLocal c770M c770S 2) c770tr.values = true := by
  decide +kernel
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 2) c770t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1014954460034) c770tl c770tr (by decide +kernel) c770tl_closed c770tr_closed
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 3778271217
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccfc33cccf30ccff2ffc80cf0fcb00d00cb0f100c00f100373f2
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 2626279217
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff2ffc8003c0343f200c00f1c3c73f2
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 2754279217
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf000cff2ffc8c030fc8032c0cb0f100c00f1c0373f2
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 2965479217
noncomputable def c774t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf33f03c30c33c03ce33c3403f2c000c3cf10c3c40cf133cc00030300c00f30003c4c00d
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 3 3 2 0x3300), c774t⟩
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  decide +kernel
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 2975079217
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30cf03c0f0f03c000c03f200f3b0c033003400f10c3c40c30000c0c030330c0cc0d
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0fcc00), (unpackWindows 3 3 2 0x3300), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 2) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 2997479217
noncomputable def c776tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x20ab011376d00000194e0ace60000ca101e000014340784f7550d000e044f707bd800002810000000ca0407800089a8000000006000004f7518077600000a040006ea3281
noncomputable def c776tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xf05227bb57b3ba000219c003eea3817ef7a000205c0038003817559c002193fbde8005ec23c14000100ecee8005ec2000089eea795670019eb2777a0017b09dde8000817
noncomputable def c776t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88494978) c776tl c776tr
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x89ee7ba81130011ba8c0018000), (unpackWindows 9 3 5 0x77bd777b67760ab00f0559c78280038000), c776t⟩
theorem c776tl_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tl.values = true := by
  decide +kernel
theorem c776tr_closed : every (GhostNGram.checkLocal c776M c776S 2) c776tr.values = true := by
  decide +kernel
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 2) c776t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88494978) c776tl c776tr (by decide +kernel) c776tl_closed c776tr_closed
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 3007079217
noncomputable def c777tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc00d0c3c40cf10f3c4cf30000c0c03003cc000f1
noncomputable def c777tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33f0fc30c33f03c300fc803fec000c0fc3
noncomputable def c777t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53005) c777tl c777tr
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c777t⟩
theorem c777tl_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tl.values = true := by
  decide +kernel
theorem c777tr_closed : every (GhostNGram.checkLocal c777M c777S 2) c777tr.values = true := by
  decide +kernel
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 2) c777t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53005) c777tl c777tr (by decide +kernel) c777tl_closed c777tr_closed
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 3010279217
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf2c0340f2c3c80f100c0031c0c70f1
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccf303fc0f333fff20fcb3f23fc8003
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 3077479217
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf33cc03333f00effc800e000f3f2c0c83f2c03403003c70f100c8ff2
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 3093479217
noncomputable def c780tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf20c3c8c00d00334c032300c7c031000c03030000c400f1
noncomputable def c780tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c300f3c03ff00fc000f3003fc3c803f230038000f
noncomputable def c780t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61682) c780tl c780tr
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 5 3 2 0x3f3c3300), c780t⟩
theorem c780tl_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tl.values = true := by
  decide +kernel
theorem c780tr_closed : every (GhostNGram.checkLocal c780M c780S 2) c780tr.values = true := by
  decide +kernel
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 2) c780t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61682) c780tl c780tr (by decide +kernel) c780tl_closed c780tr_closed
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
noncomputable def c781M : Machine 4 := unpackMachine4 3125479217
noncomputable def c781tl : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x38a8c00058ce800005e1447020073800084ca801ce01e5ca8501430001e6174e29a00001d790000000c51c0800007978541d000000003140401ce00000a0d2a3380000140400000000030000050079784c0000701e5e1388e33800001404000079785151
noncomputable def c781tr : GhostNGram.LocalTree 4 := unpackTree4 3 6 5 16 0x500797321d431300001e7b50c60000079ec738a00079a5f1ce4c0000788c000779784e4738a8c000039de38e300000e171ce280000200ca8e300000e1701430001e4d8a38e30001633a01430001e5d3801ce0007974e1ce28001d8da800070000ce17
noncomputable def c781t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 185692911133498) c781tl c781tr
noncomputable def c781S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0x1e5e10007807970000c0000), (unpackWindows 9 3 6 0x238e32a38ce2a30005001ce01430738a0001c0000), c781t⟩
theorem c781tl_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tl.values = true := by
  decide +kernel
theorem c781tr_closed : every (GhostNGram.checkLocal c781M c781S 2) c781tr.values = true := by
  decide +kernel
theorem c781t_closed : every (GhostNGram.checkLocal c781M c781S 2) c781t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 185692911133498) c781tl c781tr (by decide +kernel) c781tl_closed c781tr_closed
noncomputable def c781 : VerifiedNonhalting4 := ⟨c781M,
  GhostNGram.check_neverHalts c781M c781S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c781t_closed)⟩
noncomputable def c782M : Machine 4 := unpackMachine4 3266279217
noncomputable def c782tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf2c3cb00d03370cdc0c40f100c0c3000c70f1
noncomputable def c782tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33c00f303fc0f3fcbff2f3c83f2cfc8033
noncomputable def c782t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c782tl c782tr
noncomputable def c782S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c782t⟩
theorem c782tl_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tl.values = true := by
  decide +kernel
theorem c782tr_closed : every (GhostNGram.checkLocal c782M c782S 1) c782tr.values = true := by
  decide +kernel
theorem c782t_closed : every (GhostNGram.checkLocal c782M c782S 1) c782t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c782tl c782tr (by decide +kernel) c782tl_closed c782tr_closed
noncomputable def c782 : VerifiedNonhalting4 := ⟨c782M,
  GhostNGram.check_neverHalts c782M c782S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c782t_closed)⟩
noncomputable def c783M : Machine 4 := unpackMachine4 3349479217
noncomputable def c783tllll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x8d029b5938564ce0a7234164e1593381d029b5938564ce103a34164e1593380000000000000c00000001e4e1583000001d000015e4ca1b3a34164e159338
noncomputable def c783tlllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x740a5938564dc1b3a34000057933829c8d000015e4ce2340a6de4e1593386ce8d07938564ce0a72341e4e1593381d029b7938564ce103a340000579338
noncomputable def c783tlll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1169304358019765048) c783tllll c783tlllr
noncomputable def c783tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x1e38d04e159354a400074138564d5290078d04e159354a503a340000000e150001d05938562834000741e4e158a0d6ce8d0000000385400000138560c5018d0389000000140400000000000c5018e340a7938564dc238d02964e15937000740a7938564dc078d029e4e1593701d02890000001404000740000000a0d
noncomputable def c783tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 544093974560084848) c783tlll c783tllr
noncomputable def c783tlrll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x78d05938562934a6ce8c015e4e14140a723005793850400001c015e4e1418d03a34e15938504a6ce8d38564e14140a7234e15938506340e8c015e4e141
noncomputable def c783tlrlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x8d038c15e4e16564a6ce3215938595940a70c8564e1656638e341e4e158a4d8e38d0593856293401e341e4e158a4d1e38d07938562936340e32159385959
noncomputable def c783tlrl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 544429875362368077) c783tlrll c783tlrlr
noncomputable def c783tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x8d029b0057933a14a72340015e4ce851d029b0057933a1503a340015e4ce851d029b4e15933a16340a6d38564ce856ce8d00057933a15b3a34138564ce8529b38c00000565e503a34138564ce858e340a4e159371b5029c3057938595900740a4e159371b478d02938564dc6d8d038c00000565e4a7234138564ce85
noncomputable def c783tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 751224850512107865) c783tlrl c783tlrr
noncomputable def c783tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2562042496467391785) c783tll c783tlr
noncomputable def c783trlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x40a6ce0001598cc8e8d03800056633272340e0001598cc8e8d038000015e260000008560c51c0800000057938561e00740a0000057899c8d038000015e26
noncomputable def c783trllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 8 0x1d029c7938598cc9c8d039e4e16633240a6ce7938598cca340a7164e16633272340e5938598cc9029b3964e1663321d029c5938598cc8e8d039e4e166332
noncomputable def c783trll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1048498232337261362) c783trlll c783trllr
noncomputable def c783trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x740a000000240c740a7057938568e8d029c15e4e15a39c8d03857938568e8d029c8564e15a38e8d03857938568e40a6ce15e4e15a39029b3a15938568e3a340e8564e15a39c8d03a15938568e1e38e38564d58d0800001e1593563420001e38564d58d0801e38e1593563428e38e38564d58d08740a7215938568e
noncomputable def c783trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2540213938437907250) c783trll c783trlr
noncomputable def c783trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x1e34e1593415dc8d038000578c4f40a6ce00015e313e340a71e4e158c4f40a6ce793856313c740a71e4e158c4f3a340e00015e313ce8d039e4e158c4f1d029c593856313e340a7164e158c4f72340e593856313c00001c00000d0170000074e1583405ce8d03964e158c4f40a6ce593856313dc8d039e4e158c4f
noncomputable def c783trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x40a72315e4e1419e340e8c57938506729b3a315e4e1419ca6ce8e15938506729b3a3000005419e340e8e15938506740a7238564e1419e38d028579385b5b00740a15e4e16d6c78d028579385b5b1e340a8564e16d6c78e38d38564d0578e38e34e1593415c01d02a159385b5b8e340a8564e16d6e340e8c000015067
noncomputable def c783trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 8506730428551255) c783trrl c783trrr
noncomputable def c783tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1048498136537893123) c783trl c783trr
noncomputable def c783t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 3229442) c783tl c783tr
noncomputable def c783S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 4 6 0x15e4e18564e100015e7938565938560057934e15930000054e1583000003000000), (unpackWindows 26 4 6 0x8e38e31e38e30078e340a72329b3a38d03a30001e38d029c1d029c8d029b1d029b8e38d01e38d029c8d06ce8d040e8d00078d00001d040a6ce72340e3a340e8e340a1e340a00740a000007000000), c783t⟩
theorem c783tllll_closed : every (GhostNGram.checkLocal c783M c783S 3) c783tllll.values = true := by
  decide +kernel
theorem c783tlllr_closed : every (GhostNGram.checkLocal c783M c783S 3) c783tlllr.values = true := by
  decide +kernel
theorem c783tlll_closed : every (GhostNGram.checkLocal c783M c783S 3) c783tlll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1169304358019765048) c783tllll c783tlllr (by decide +kernel) c783tllll_closed c783tlllr_closed
theorem c783tllr_closed : every (GhostNGram.checkLocal c783M c783S 3) c783tllr.values = true := by
  decide +kernel
theorem c783tll_closed : every (GhostNGram.checkLocal c783M c783S 3) c783tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 544093974560084848) c783tlll c783tllr (by decide +kernel) c783tlll_closed c783tllr_closed
theorem c783tlrll_closed : every (GhostNGram.checkLocal c783M c783S 3) c783tlrll.values = true := by
  decide +kernel
theorem c783tlrlr_closed : every (GhostNGram.checkLocal c783M c783S 3) c783tlrlr.values = true := by
  decide +kernel
theorem c783tlrl_closed : every (GhostNGram.checkLocal c783M c783S 3) c783tlrl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 544429875362368077) c783tlrll c783tlrlr (by decide +kernel) c783tlrll_closed c783tlrlr_closed
theorem c783tlrr_closed : every (GhostNGram.checkLocal c783M c783S 3) c783tlrr.values = true := by
  decide +kernel
theorem c783tlr_closed : every (GhostNGram.checkLocal c783M c783S 3) c783tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 751224850512107865) c783tlrl c783tlrr (by decide +kernel) c783tlrl_closed c783tlrr_closed
theorem c783tl_closed : every (GhostNGram.checkLocal c783M c783S 3) c783tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2562042496467391785) c783tll c783tlr (by decide +kernel) c783tll_closed c783tlr_closed
theorem c783trlll_closed : every (GhostNGram.checkLocal c783M c783S 3) c783trlll.values = true := by
  decide +kernel
theorem c783trllr_closed : every (GhostNGram.checkLocal c783M c783S 3) c783trllr.values = true := by
  decide +kernel
theorem c783trll_closed : every (GhostNGram.checkLocal c783M c783S 3) c783trll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1048498232337261362) c783trlll c783trllr (by decide +kernel) c783trlll_closed c783trllr_closed
theorem c783trlr_closed : every (GhostNGram.checkLocal c783M c783S 3) c783trlr.values = true := by
  decide +kernel
theorem c783trl_closed : every (GhostNGram.checkLocal c783M c783S 3) c783trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2540213938437907250) c783trll c783trlr (by decide +kernel) c783trll_closed c783trlr_closed
theorem c783trrl_closed : every (GhostNGram.checkLocal c783M c783S 3) c783trrl.values = true := by
  decide +kernel
theorem c783trrr_closed : every (GhostNGram.checkLocal c783M c783S 3) c783trrr.values = true := by
  decide +kernel
theorem c783trr_closed : every (GhostNGram.checkLocal c783M c783S 3) c783trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 8506730428551255) c783trrl c783trrr (by decide +kernel) c783trrl_closed c783trrr_closed
theorem c783tr_closed : every (GhostNGram.checkLocal c783M c783S 3) c783tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1048498136537893123) c783trl c783trr (by decide +kernel) c783trl_closed c783trr_closed
theorem c783t_closed : every (GhostNGram.checkLocal c783M c783S 3) c783t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 3229442) c783tl c783tr (by decide +kernel) c783tl_closed c783tr_closed
noncomputable def c783 : VerifiedNonhalting4 := ⟨c783M,
  GhostNGram.check_neverHalts c783M c783S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c783t_closed)⟩
noncomputable def c784M : Machine 4 := unpackMachine4 3381479217
noncomputable def c784tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x65382c3980016db60ac177377501e13ed543400076a328101e000014340039773ec1ffe00000a059680000281b7e00000a0407800bb9a8000000006000004fb518082920000a040000003281
noncomputable def c784tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xf056e7dc57000fda8e05d58700bb64ffffe000205d96f8000817b7fe000205c00380038173c14000120edff8005fc2fffe0017f09ccb0005fc20001b9f6a78f050005da665be0017f09ccb0000817
noncomputable def c784t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 88494978) c784tl c784tr
noncomputable def c784S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xdcfa02ee7da9773000bda8c0018000), (unpackWindows 11 3 5 0x1fffedffb2df82b0e6580782b0ec39878280038000), c784t⟩
theorem c784tl_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tl.values = true := by
  decide +kernel
theorem c784tr_closed : every (GhostNGram.checkLocal c784M c784S 2) c784tr.values = true := by
  decide +kernel
theorem c784t_closed : every (GhostNGram.checkLocal c784M c784S 2) c784t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 88494978) c784tl c784tr (by decide +kernel) c784tl_closed c784tr_closed
noncomputable def c784 : VerifiedNonhalting4 := ⟨c784M,
  GhostNGram.check_neverHalts c784M c784S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c784t_closed)⟩
noncomputable def c785M : Machine 4 := unpackMachine4 3394279217
noncomputable def c785t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccf00ccff2ffcbc330fc8c32f0cb0f100c00f1c0373f2
noncomputable def c785S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c785t⟩
theorem c785t_closed : every (GhostNGram.checkLocal c785M c785S 1) c785t.values = true := by
  decide +kernel
noncomputable def c785 : VerifiedNonhalting4 := ⟨c785M,
  GhostNGram.check_neverHalts c785M c785S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c785t_closed)⟩
noncomputable def c786M : Machine 4 := unpackMachine4 3605479217
noncomputable def c786tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffc40cf10cfc4cff0000c00f30303c000f1
noncomputable def c786tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf33f0ff30c33f003333c3403f203f3b03f3
noncomputable def c786t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c786tl c786tr
noncomputable def c786S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c786t⟩
theorem c786tl_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tl.values = true := by
  decide +kernel
theorem c786tr_closed : every (GhostNGram.checkLocal c786M c786S 2) c786tr.values = true := by
  decide +kernel
theorem c786t_closed : every (GhostNGram.checkLocal c786M c786S 2) c786t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c786tl c786tr (by decide +kernel) c786tl_closed c786tr_closed
noncomputable def c786 : VerifiedNonhalting4 := ⟨c786M,
  GhostNGram.check_neverHalts c786M c786S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c786t_closed)⟩
noncomputable def c787M : Machine 4 := unpackMachine4 3615079217
noncomputable def c787tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x74000002835029c00000501000000003140400005890c50140e3000094da0a850000005010000000000c0000007d6243000074000094ca2185000000501
noncomputable def c787tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x2537d61e2a140025339f40000003147020000090c51c09055000024a4d40e3000006896140e0094df310001c02537d05029c2537d959
noncomputable def c787tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1994968418829) c787tll c787tlr
noncomputable def c787trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x137d6240d540a4df661721d0280000240ce31a000009031d028000585c9540a0001617240a8400058508a861000161428618400058508740a4df66172
noncomputable def c787trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x214150094d07f1d02937d6709e140e00024c4f40a8494df419c00075890d0172a1840000405e1861000010170001c0003405d540a00001c27
noncomputable def c787tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 284365489704983) c787trl c787trr
noncomputable def c787t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 185062175266106) c787tl c787tr
noncomputable def c787S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 6 0x2537d37d60094df5890002562430000c0000), (unpackWindows 13 3 6 0x218612a18502a185054a8504154001d085039038c55028740a0001c0000), c787t⟩
theorem c787tll_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tll.values = true := by
  decide +kernel
theorem c787tlr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tlr.values = true := by
  decide +kernel
theorem c787tl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1994968418829) c787tll c787tlr (by decide +kernel) c787tll_closed c787tlr_closed
theorem c787trl_closed : every (GhostNGram.checkLocal c787M c787S 2) c787trl.values = true := by
  decide +kernel
theorem c787trr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787trr.values = true := by
  decide +kernel
theorem c787tr_closed : every (GhostNGram.checkLocal c787M c787S 2) c787tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 284365489704983) c787trl c787trr (by decide +kernel) c787trl_closed c787trr_closed
theorem c787t_closed : every (GhostNGram.checkLocal c787M c787S 2) c787t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 185062175266106) c787tl c787tr (by decide +kernel) c787tl_closed c787tr_closed
noncomputable def c787 : VerifiedNonhalting4 := ⟨c787M,
  GhostNGram.check_neverHalts c787M c787S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c787t_closed)⟩
noncomputable def c788M : Machine 4 := unpackMachine4 3637479217
noncomputable def c788tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x7d70c5018614000001405029c000005010000000031405838c000253680000000000c0000004df5c3000074000094ca0a85000000501
noncomputable def c788tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x170c51c0902980094ce7d0000000c51c0800070094df410074137d72835838c00001a252983802537cc5855000024a4d
noncomputable def c788tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1992864827917) c788tll c788tlr
noncomputable def c788trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x38c680000240d540a000161721d0280000240e18610001614240a6094df54e902a1000161422a18400058508740a00016172
noncomputable def c788trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x29854025341fca60e00024c4f1d02894df617c00077d70d0172a1840000405e1861000010170001c0003405d540a00001c27
noncomputable def c788tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 284365489704983) c788trl c788trr
noncomputable def c788t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 624416542) c788tl c788tr
noncomputable def c788S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 6 0x94df4df5c025300025f5c30000c0000), (unpackWindows 13 3 6 0x218612a18502a140a60a6156154001d029839838c55028740a0001c0000), c788t⟩
theorem c788tll_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tll.values = true := by
  decide +kernel
theorem c788tlr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tlr.values = true := by
  decide +kernel
theorem c788tl_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1992864827917) c788tll c788tlr (by decide +kernel) c788tll_closed c788tlr_closed
theorem c788trl_closed : every (GhostNGram.checkLocal c788M c788S 2) c788trl.values = true := by
  decide +kernel
theorem c788trr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788trr.values = true := by
  decide +kernel
theorem c788tr_closed : every (GhostNGram.checkLocal c788M c788S 2) c788tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 284365489704983) c788trl c788trr (by decide +kernel) c788trl_closed c788trr_closed
theorem c788t_closed : every (GhostNGram.checkLocal c788M c788S 2) c788t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 624416542) c788tl c788tr (by decide +kernel) c788tl_closed c788tr_closed
noncomputable def c788 : VerifiedNonhalting4 := ⟨c788M,
  GhostNGram.check_neverHalts c788M c788S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c788t_closed)⟩
noncomputable def c789M : Machine 4 := unpackMachine4 3647079217
noncomputable def c789tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x246538262a897de5140000065382000e04beec4076000050d01d978a5436926000953d0000000ca07396000028162a80000a0407600097a8000000006000005e2918056580000a040004523281
noncomputable def c789tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1549012f65f9314000289cec53ef1a27000e000d85d59c8000617ce72000185c003c5236170000fbc520e4c50005cd23b14000120f39c8005cb262b200172c959c8005cb23b1400173498ac8000617
noncomputable def c789t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 39811230) c789tl c789tr
noncomputable def c789S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x4beefbc4097de290013148c0018000), (unpackWindows 11 3 5 0x19ce559cb15962a8aa4a92600ec931476280038000), c789t⟩
theorem c789tl_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tl.values = true := by
  decide +kernel
theorem c789tr_closed : every (GhostNGram.checkLocal c789M c789S 2) c789tr.values = true := by
  decide +kernel
theorem c789t_closed : every (GhostNGram.checkLocal c789M c789S 2) c789t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 39811230) c789tl c789tr (by decide +kernel) c789tl_closed c789tr_closed
noncomputable def c789 : VerifiedNonhalting4 := ⟨c789M,
  GhostNGram.check_neverHalts c789M c789S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c789t_closed)⟩
noncomputable def c790M : Machine 4 := unpackMachine4 3650279217
noncomputable def c790t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xccff33cff2ffc8033c0343f200c00f1c3c73f2
noncomputable def c790S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c790t⟩
theorem c790t_closed : every (GhostNGram.checkLocal c790M c790S 1) c790t.values = true := by
  decide +kernel
noncomputable def c790 : VerifiedNonhalting4 := ⟨c790M,
  GhostNGram.check_neverHalts c790M c790S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c790t_closed)⟩
noncomputable def c791M : Machine 4 := unpackMachine4 2562295217
noncomputable def c791t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfcc340cd0fc80f100c0c300cc300d
noncomputable def c791S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c791t⟩
theorem c791t_closed : every (GhostNGram.checkLocal c791M c791S 1) c791t.values = true := by
  decide +kernel
noncomputable def c791 : VerifiedNonhalting4 := ⟨c791M,
  GhostNGram.check_neverHalts c791M c791S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c791t_closed)⟩
noncomputable def c792M : Machine 4 := unpackMachine4 2635903217
noncomputable def c792t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc03333c0ce0fc800e0f38cf1c034c3100c303003c4032
noncomputable def c792S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c792t⟩
theorem c792t_closed : every (GhostNGram.checkLocal c792M c792S 1) c792t.values = true := by
  decide +kernel
noncomputable def c792 : VerifiedNonhalting4 := ⟨c792M,
  GhostNGram.check_neverHalts c792M c792S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c792t_closed)⟩
noncomputable def c793M : Machine 4 := unpackMachine4 3275903217
noncomputable def c793tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x700029f3958c4c0003709400160dc519316e158371464c401ce00000a0d0000000000c00c4c9000003000000000031406184e00000a0d
noncomputable def c793tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x163000004ca800000031470200000029f587a16ce003711510163000dc5136158c0037144d01b3800dc4545b84e0000d171
noncomputable def c793tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 484201728220985) c793tll c793tlr
noncomputable def c793trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 9 0x1b85600028c7e01b85c5196d6a16e171465b5a00058000a31f9b85b0dc4613a01b8400d184ea16e10034613a0006c371184e8000071465b5a
noncomputable def c793trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x6e16c3714399e16e100370e470006c3714399db8610000ce4785b84029f5a196313000009030001c0003385c06e100370e47
noncomputable def c793tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7563448407686) c793trl c793trr
noncomputable def c793t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 586640993030954) c793tl c793tr
noncomputable def c793S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 6 0xdc0dc50000a0000c0000), (unpackWindows 12 3 6 0x6e18616e101b85b85b0006db85600059631385630058c0001c0000), c793t⟩
theorem c793tll_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tll.values = true := by
  decide +kernel
theorem c793tlr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tlr.values = true := by
  decide +kernel
theorem c793tl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 484201728220985) c793tll c793tlr (by decide +kernel) c793tll_closed c793tlr_closed
theorem c793trl_closed : every (GhostNGram.checkLocal c793M c793S 2) c793trl.values = true := by
  decide +kernel
theorem c793trr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793trr.values = true := by
  decide +kernel
theorem c793tr_closed : every (GhostNGram.checkLocal c793M c793S 2) c793tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7563448407686) c793trl c793trr (by decide +kernel) c793trl_closed c793trr_closed
theorem c793t_closed : every (GhostNGram.checkLocal c793M c793S 2) c793t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 586640993030954) c793tl c793tr (by decide +kernel) c793tl_closed c793tr_closed
noncomputable def c793 : VerifiedNonhalting4 := ⟨c793M,
  GhostNGram.check_neverHalts c793M c793S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c793t_closed)⟩
noncomputable def c794M : Machine 4 := unpackMachine4 2581503217
noncomputable def c794t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccfcc343f203380f100c033030c700d
noncomputable def c794S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c794t⟩
theorem c794t_closed : every (GhostNGram.checkLocal c794M c794S 1) c794t.values = true := by
  decide +kernel
noncomputable def c794 : VerifiedNonhalting4 := ⟨c794M,
  GhostNGram.check_neverHalts c794M c794S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c794t_closed)⟩
noncomputable def c795M : Machine 4 := unpackMachine4 2975103217
noncomputable def c795t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf0fc80ce0c0f00d00c0c3103c730d
noncomputable def c795S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c795t⟩
theorem c795t_closed : every (GhostNGram.checkLocal c795M c795S 1) c795t.values = true := by
  decide +kernel
noncomputable def c795 : VerifiedNonhalting4 := ⟨c795M,
  GhostNGram.check_neverHalts c795M c795S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c795t_closed)⟩
noncomputable def c796M : Machine 4 := unpackMachine4 3615103217
noncomputable def c796t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0cccccf0fcb0cdcf340cec0340f10fc4c3100c00f03cc730d
noncomputable def c796S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c796t⟩
theorem c796t_closed : every (GhostNGram.checkLocal c796M c796S 1) c796t.values = true := by
  decide +kernel
noncomputable def c796 : VerifiedNonhalting4 := ⟨c796M,
  GhostNGram.check_neverHalts c796M c796S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c796t_closed)⟩
noncomputable def c797M : Machine 4 := unpackMachine4 2667903217
noncomputable def c797tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcbcf1c037c32f0c40f100c303030c4cf1
noncomputable def c797tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xccf3ffbffef00fcfef0f80fe33f83fe
noncomputable def c797t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c797tl c797tr
noncomputable def c797S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c797t⟩
theorem c797tl_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tl.values = true := by
  decide +kernel
theorem c797tr_closed : every (GhostNGram.checkLocal c797M c797S 1) c797tr.values = true := by
  decide +kernel
theorem c797t_closed : every (GhostNGram.checkLocal c797M c797S 1) c797t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c797tl c797tr (by decide +kernel) c797tl_closed c797tr_closed
noncomputable def c797 : VerifiedNonhalting4 := ⟨c797M,
  GhostNGram.check_neverHalts c797M c797S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c797t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part196
