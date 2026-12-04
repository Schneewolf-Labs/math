import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c2417M : Machine 4 := unpackMachine4 393437537
noncomputable def c2417tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031003c40f3c00cf0c33c33cf00cf00f3c33330000c0333003cc33cf0
noncomputable def c2417tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xccfd00ff4c0fd30cf4cf3d033f4cff1c00f403f1033c4ccf130fc4c03d
noncomputable def c2417tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c2417tll c2417tlr
noncomputable def c2417trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ccecf33830cecfc38c0cecc338330eccc38300e33ff73032cc0383f0e
noncomputable def c2417trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff0f3fc30cf0f33c303f0c3cc3cf30c30c3cff38c0c3cc30c03c3
noncomputable def c2417tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c2417trl c2417trr
noncomputable def c2417t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2417tl c2417tr
noncomputable def c2417S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2417t⟩
theorem c2417tll_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417tll.values = true := by
  decide +kernel
theorem c2417tlr_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417tlr.values = true := by
  decide +kernel
theorem c2417tl_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c2417tll c2417tlr (by decide +kernel) c2417tll_closed c2417tlr_closed
theorem c2417trl_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417trl.values = true := by
  decide +kernel
theorem c2417trr_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417trr.values = true := by
  decide +kernel
theorem c2417tr_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c2417trl c2417trr (by decide +kernel) c2417trl_closed c2417trr_closed
theorem c2417t_closed : every (GhostNGram.checkLocal c2417M c2417S 2) c2417t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2417tl c2417tr (by decide +kernel) c2417tl_closed c2417tr_closed
noncomputable def c2417 : VerifiedNonhalting4 := ⟨c2417M,
  GhostNGram.check_neverHalts c2417M c2417S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2417t_closed)⟩
noncomputable def c2418M : Machine 4 := unpackMachine4 393437557
noncomputable def c2418tll : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1b4c80c501856856000000140400000000000c50175d74e79b4de4610015d39e6d37918415d74e79b4de461000053000000050115d74e65e2de4610000531978b7918400574e65e2de4610000014001979b300000000000000c00000001e6d3203003a15a100065e6d61d75d39978b79184
noncomputable def c2418tlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x15d38065e2e17914c85600065e2db5d3a158001978b6d15d75d6d379174e4000575b4de45d3900575d6d379174e5d75d75b4de45d3915d75d78b79174e4000575e2de45d3900575d78b79174e4000531979b4e121005314000000647568565000000191d00000578b79174c5d75d75e2de45d39
noncomputable def c2418tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1709626133) c2418tll c2418tlr
noncomputable def c2418trl : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x15d75978b78e4675d3a100065e58b8000575978b78e468568560000075058000015e6d320c0e00014c0000075058574e8400197962e5a15850000001c09d3a158065e6d3850053050000001c09d75d39979b4e17975d74e01978b85e4575d39979b4e17974e85600001985e4000014000000c0e
noncomputable def c2418trr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1d74e85979b4de5b75d3a101978b796c574e85979b4de5b00532101978b796c000530000065e53856856000019794c574e84065e2de5b3a15a10000005998014c84065e6d64e75d3a101979b5938575d75e6d378e4675d75d65e2de3918015d75e6d378e4675d75d79b4de3918000001979b4c803
noncomputable def c2418tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 393457321742143046) c2418trl c2418trr
noncomputable def c2418t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 393453090883428729) c2418tl c2418tr
noncomputable def c2418S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 4 6 0x65e79b4de65e2de01979b00001965e6d301978b79b4c8000000), (unpackWindows 16 4 6 0x3a15a175d3a115d3a100532175d75d15d75d00575d00015d85685674e85675d74e15d74e00574e00014c000005000000), c2418t⟩
theorem c2418tll_closed : every (GhostNGram.checkLocal c2418M c2418S 3) c2418tll.values = true := by
  decide +kernel
theorem c2418tlr_closed : every (GhostNGram.checkLocal c2418M c2418S 3) c2418tlr.values = true := by
  decide +kernel
theorem c2418tl_closed : every (GhostNGram.checkLocal c2418M c2418S 3) c2418tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1709626133) c2418tll c2418tlr (by decide +kernel) c2418tll_closed c2418tlr_closed
theorem c2418trl_closed : every (GhostNGram.checkLocal c2418M c2418S 3) c2418trl.values = true := by
  decide +kernel
theorem c2418trr_closed : every (GhostNGram.checkLocal c2418M c2418S 3) c2418trr.values = true := by
  decide +kernel
theorem c2418tr_closed : every (GhostNGram.checkLocal c2418M c2418S 3) c2418tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 393457321742143046) c2418trl c2418trr (by decide +kernel) c2418trl_closed c2418trr_closed
theorem c2418t_closed : every (GhostNGram.checkLocal c2418M c2418S 3) c2418t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 393453090883428729) c2418tl c2418tr (by decide +kernel) c2418tl_closed c2418tr_closed
noncomputable def c2418 : VerifiedNonhalting4 := ⟨c2418M,
  GhostNGram.check_neverHalts c2418M c2418S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2418t_closed)⟩
noncomputable def c2419M : Machine 4 := unpackMachine4 393437577
noncomputable def c2419tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303c40cf1300c40f3c33cf000f100cf03f30cfcc33330000c0333003cc0c33c
noncomputable def c2419tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30ff4cffdc33f4c0fd033f4ccfd003f4c33d33cf7003d30fc4cff1300f700fd
noncomputable def c2419tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c2419tll c2419tlr
noncomputable def c2419trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc33b3ccecfc3b330e0fc38c0cecc0380ff20c03b3cf2033c83cf200fc8330e
noncomputable def c2419trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff0f3fc30cf0c03c330f0f33c30f30c30c3cc30f3fce30f3b33ce3030f3cc3
noncomputable def c2419tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c2419trl c2419trr
noncomputable def c2419t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2419tl c2419tr
noncomputable def c2419S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2419t⟩
theorem c2419tll_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tll.values = true := by
  decide +kernel
theorem c2419tlr_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tlr.values = true := by
  decide +kernel
theorem c2419tl_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c2419tll c2419tlr (by decide +kernel) c2419tll_closed c2419tlr_closed
theorem c2419trl_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419trl.values = true := by
  decide +kernel
theorem c2419trr_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419trr.values = true := by
  decide +kernel
theorem c2419tr_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c2419trl c2419trr (by decide +kernel) c2419trl_closed c2419trr_closed
theorem c2419t_closed : every (GhostNGram.checkLocal c2419M c2419S 2) c2419t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2419tl c2419tr (by decide +kernel) c2419tl_closed c2419tr_closed
noncomputable def c2419 : VerifiedNonhalting4 := ⟨c2419M,
  GhostNGram.check_neverHalts c2419M c2419S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2419t_closed)⟩
noncomputable def c2420M : Machine 4 := unpackMachine4 393437597
noncomputable def c2420tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300c4c33c03cf0cf3ccccc00f30000c003300ccc0033c
noncomputable def c2420tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfd300f4c33d33cf4c3f1303c40cf1333c7003d
noncomputable def c2420tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c2420tll c2420tlr
noncomputable def c2420trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330ce0fc3b3f0e30338330ecc0c8300ecc03b330e
noncomputable def c2420trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c3cf30c03c30cf0c0cc33030c30c3cc30c3cc3
noncomputable def c2420tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c2420trl c2420trr
noncomputable def c2420t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52477) c2420tl c2420tr
noncomputable def c2420S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fc300), (unpackWindows 4 3 2 0xcc3300), c2420t⟩
theorem c2420tll_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tll.values = true := by
  decide +kernel
theorem c2420tlr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tlr.values = true := by
  decide +kernel
theorem c2420tl_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c2420tll c2420tlr (by decide +kernel) c2420tll_closed c2420tlr_closed
theorem c2420trl_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420trl.values = true := by
  decide +kernel
theorem c2420trr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420trr.values = true := by
  decide +kernel
theorem c2420tr_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c2420trl c2420trr (by decide +kernel) c2420trl_closed c2420trr_closed
theorem c2420t_closed : every (GhostNGram.checkLocal c2420M c2420S 2) c2420t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52477) c2420tl c2420tr (by decide +kernel) c2420tl_closed c2420tr_closed
noncomputable def c2420 : VerifiedNonhalting4 := ⟨c2420M,
  GhostNGram.check_neverHalts c2420M c2420S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2420t_closed)⟩
noncomputable def c2421M : Machine 4 := unpackMachine4 457437217
noncomputable def c2421tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3d03c70f1cfc733100c30310cc4f31
noncomputable def c2421tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccb3fd30cb0fd0cf733d03f43fd
noncomputable def c2421tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2421tll c2421tlr
noncomputable def c2421trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33380cec338c0ef3c8ff2ffc8f0e
noncomputable def c2421trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f0c3c3cf0f0c3cf38fce030ccc3
noncomputable def c2421tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 974) c2421trl c2421trr
noncomputable def c2421t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2421tl c2421tr
noncomputable def c2421S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2421t⟩
theorem c2421tll_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tll.values = true := by
  decide +kernel
theorem c2421tlr_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tlr.values = true := by
  decide +kernel
theorem c2421tl_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2421tll c2421tlr (by decide +kernel) c2421tll_closed c2421tlr_closed
theorem c2421trl_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421trl.values = true := by
  decide +kernel
theorem c2421trr_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421trr.values = true := by
  decide +kernel
theorem c2421tr_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 974) c2421trl c2421trr (by decide +kernel) c2421trl_closed c2421trr_closed
theorem c2421t_closed : every (GhostNGram.checkLocal c2421M c2421S 1) c2421t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2421tl c2421tr (by decide +kernel) c2421tl_closed c2421tr_closed
noncomputable def c2421 : VerifiedNonhalting4 := ⟨c2421M,
  GhostNGram.check_neverHalts c2421M c2421S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2421t_closed)⟩
noncomputable def c2422M : Machine 4 := unpackMachine4 8265437217
noncomputable def c2422tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc30f400f1c00f4c331000c0c031330c4cf31
noncomputable def c2422tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xccccb3032cf0cb03fdc3cf700fdc33f70ffd
noncomputable def c2422tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197437) c2422tll c2422tlr
noncomputable def c2422trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x333383c0e3033b3ff2cc3cb3cf2ccfc8300e
noncomputable def c2422trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303cc3c333f0cc0c333f3833030fc0cccc3
noncomputable def c2422tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c2422trl c2422trr
noncomputable def c2422t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212786) c2422tl c2422tr
noncomputable def c2422S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2422t⟩
theorem c2422tll_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tll.values = true := by
  decide +kernel
theorem c2422tlr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tlr.values = true := by
  decide +kernel
theorem c2422tl_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197437) c2422tll c2422tlr (by decide +kernel) c2422tll_closed c2422tlr_closed
theorem c2422trl_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422trl.values = true := by
  decide +kernel
theorem c2422trr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422trr.values = true := by
  decide +kernel
theorem c2422tr_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c2422trl c2422trr (by decide +kernel) c2422trl_closed c2422trr_closed
theorem c2422t_closed : every (GhostNGram.checkLocal c2422M c2422S 2) c2422t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212786) c2422tl c2422tr (by decide +kernel) c2422tl_closed c2422tr_closed
noncomputable def c2422 : VerifiedNonhalting4 := ⟨c2422M,
  GhostNGram.check_neverHalts c2422M c2422S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2422t_closed)⟩
noncomputable def c2423M : Machine 4 := unpackMachine4 14665437217
noncomputable def c2423tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33f100f733103c70f133c0ff000c0c303cc3031
noncomputable def c2423tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff23038c323cc8cf2c3f43fd0cf733d03f73fd
noncomputable def c2423tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2423tll c2423tlr
noncomputable def c2423trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303cc0c003c00cc030f3b3ce033b0ce3338fce
noncomputable def c2423trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccfc03fc0fc33f0f0f3c3030f0c3330cfc3
noncomputable def c2423tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3843) c2423trl c2423trr
noncomputable def c2423t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2423tl c2423tr
noncomputable def c2423S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c2423t⟩
theorem c2423tll_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tll.values = true := by
  decide +kernel
theorem c2423tlr_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tlr.values = true := by
  decide +kernel
theorem c2423tl_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2423tll c2423tlr (by decide +kernel) c2423tll_closed c2423tlr_closed
theorem c2423trl_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423trl.values = true := by
  decide +kernel
theorem c2423trr_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423trr.values = true := by
  decide +kernel
theorem c2423tr_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3843) c2423trl c2423trr (by decide +kernel) c2423trl_closed c2423trr_closed
theorem c2423t_closed : every (GhostNGram.checkLocal c2423M c2423S 1) c2423t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2423tl c2423tr (by decide +kernel) c2423tl_closed c2423tr_closed
noncomputable def c2423 : VerifiedNonhalting4 := ⟨c2423M,
  GhostNGram.check_neverHalts c2423M c2423S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2423t_closed)⟩
noncomputable def c2424M : Machine 4 := unpackMachine4 21065437217
noncomputable def c2424tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3003d300f4cf31003c403f1300c4cc31000c000f0033c0c331
noncomputable def c2424tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33032cf0cb0cfdc0ff70ffdc3cf4cf3d330f7033d30cf700fd
noncomputable def c2424tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199741) c2424tll c2424tlr
noncomputable def c2424trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccce0f3383c0e3033830ceccfcb3ff2cfccb30f2cf3c8300e
noncomputable def c2424trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3f00cfc3cc330f0ccfc33030c30c333f3833030fc0cccc3
noncomputable def c2424tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c2424trl c2424trr
noncomputable def c2424t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209714) c2424tl c2424tr
noncomputable def c2424S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c2424t⟩
theorem c2424tll_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tll.values = true := by
  decide +kernel
theorem c2424tlr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tlr.values = true := by
  decide +kernel
theorem c2424tl_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199741) c2424tll c2424tlr (by decide +kernel) c2424tll_closed c2424tlr_closed
theorem c2424trl_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424trl.values = true := by
  decide +kernel
theorem c2424trr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424trr.values = true := by
  decide +kernel
theorem c2424tr_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c2424trl c2424trr (by decide +kernel) c2424trl_closed c2424trr_closed
theorem c2424t_closed : every (GhostNGram.checkLocal c2424M c2424S 2) c2424t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209714) c2424tl c2424tr (by decide +kernel) c2424tl_closed c2424tr_closed
noncomputable def c2424 : VerifiedNonhalting4 := ⟨c2424M,
  GhostNGram.check_neverHalts c2424M c2424S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2424t_closed)⟩
noncomputable def c2425M : Machine 4 := unpackMachine4 713437337
noncomputable def c2425tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf033300c330303c30000c03030030c0c00c
noncomputable def c2425tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c4cc3130cc730cc30c33330c0c330c031
noncomputable def c2425tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 780) c2425tll c2425tlr
noncomputable def c2425trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3cb3c32ccccb00fdc30f7033d003f73032
noncomputable def c2425trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30fccccf300fccc3ce0f038c0ce33338c0f3
noncomputable def c2425tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2425trl c2425trr
noncomputable def c2425t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c2425tl c2425tr
noncomputable def c2425S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2425t⟩
theorem c2425tll_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tll.values = true := by
  decide +kernel
theorem c2425tlr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tlr.values = true := by
  decide +kernel
theorem c2425tl_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 780) c2425tll c2425tlr (by decide +kernel) c2425tll_closed c2425tlr_closed
theorem c2425trl_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425trl.values = true := by
  decide +kernel
theorem c2425trr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425trr.values = true := by
  decide +kernel
theorem c2425tr_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2425trl c2425trr (by decide +kernel) c2425trl_closed c2425trr_closed
theorem c2425t_closed : every (GhostNGram.checkLocal c2425M c2425S 2) c2425t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c2425tl c2425tr (by decide +kernel) c2425tl_closed c2425tr_closed
noncomputable def c2425 : VerifiedNonhalting4 := ⟨c2425M,
  GhostNGram.check_neverHalts c2425M c2425S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2425t_closed)⟩
noncomputable def c2426M : Machine 4 := unpackMachine4 713437537
noncomputable def c2426tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c40ff13fff00ffc0fff0c0310cff0c0fc3c3f00ff0000c033f0cc0f0f3fc
noncomputable def c2426tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff30ffccc0f30cf383fce0cfcf30320c0380ffd303f4c3fd33ff4c0ce
noncomputable def c2426t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196669) c2426tl c2426tr
noncomputable def c2426S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2426t⟩
theorem c2426tl_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426tl.values = true := by
  decide +kernel
theorem c2426tr_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426tr.values = true := by
  decide +kernel
theorem c2426t_closed : every (GhostNGram.checkLocal c2426M c2426S 2) c2426t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196669) c2426tl c2426tr (by decide +kernel) c2426tl_closed c2426tr_closed
noncomputable def c2426 : VerifiedNonhalting4 := ⟨c2426M,
  GhostNGram.check_neverHalts c2426M c2426S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2426t_closed)⟩
noncomputable def c2427M : Machine 4 := unpackMachine4 1033437237
noncomputable def c2427tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f4c0fd300c400f103fc400cc00f300ff0000c033f0000300fcc
noncomputable def c2427tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff30ffcc3fce303cc33f30c038c0ce03ff4cffdcc0c833ce
noncomputable def c2427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2427tl c2427tr
noncomputable def c2427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2427t⟩
theorem c2427tl_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427tl.values = true := by
  decide +kernel
theorem c2427tr_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427tr.values = true := by
  decide +kernel
theorem c2427t_closed : every (GhostNGram.checkLocal c2427M c2427S 2) c2427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2427tl c2427tr (by decide +kernel) c2427tl_closed c2427tr_closed
noncomputable def c2427 : VerifiedNonhalting4 := ⟨c2427M,
  GhostNGram.check_neverHalts c2427M c2427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2427t_closed)⟩
noncomputable def c2428M : Machine 4 := unpackMachine4 1033437257
noncomputable def c2428tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fd30ff40ff1c00f4c0fd03f30c031000c033f003fc000f1
noncomputable def c2428tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc0f30cfcc0ff33033833ce33ff730320c0383fce
noncomputable def c2428t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2428tl c2428tr
noncomputable def c2428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2428t⟩
theorem c2428tl_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tl.values = true := by
  decide +kernel
theorem c2428tr_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428tr.values = true := by
  decide +kernel
theorem c2428t_closed : every (GhostNGram.checkLocal c2428M c2428S 2) c2428t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2428tl c2428tr (by decide +kernel) c2428tl_closed c2428tr_closed
noncomputable def c2428 : VerifiedNonhalting4 := ⟨c2428M,
  GhostNGram.check_neverHalts c2428M c2428S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2428t_closed)⟩
noncomputable def c2429M : Machine 4 := unpackMachine4 1033437277
noncomputable def c2429tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fd03ff4c0fdc00f400fd00ff4c031003c40ff0000c033f003f300ff1
noncomputable def c2429tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff3303cc03f30cfcc33ce03f38c0cecc0c8300e00f383fce
noncomputable def c2429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2429tl c2429tr
noncomputable def c2429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2429t⟩
theorem c2429tl_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tl.values = true := by
  decide +kernel
theorem c2429tr_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429tr.values = true := by
  decide +kernel
theorem c2429t_closed : every (GhostNGram.checkLocal c2429M c2429S 2) c2429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2429tl c2429tr (by decide +kernel) c2429tl_closed c2429tr_closed
noncomputable def c2429 : VerifiedNonhalting4 := ⟨c2429M,
  GhostNGram.check_neverHalts c2429M c2429S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2429t_closed)⟩
noncomputable def c2430M : Machine 4 := unpackMachine4 1033437337
noncomputable def c2430tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfcc33f300ff000f30c3cccfcc033f0000c00f300fcc333f0
noncomputable def c2430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcfd333f4c03d33cf4c0fd03fc4cff1003c40cf130fc7003d
noncomputable def c2430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2430tll c2430tlr
noncomputable def c2430trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ce0ff3b30cecf33833ce0c0383f0e03ff4cffdcc0c8c0ce
noncomputable def c2430trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcc33f3ccfcc0ff30f3cf3cf3303cc30f3cc3cc03f3
noncomputable def c2430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212942) c2430trl c2430trr
noncomputable def c2430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c2430tl c2430tr
noncomputable def c2430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2430t⟩
theorem c2430tll_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tll.values = true := by
  decide +kernel
theorem c2430tlr_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tlr.values = true := by
  decide +kernel
theorem c2430tl_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2430tll c2430tlr (by decide +kernel) c2430tll_closed c2430tlr_closed
theorem c2430trl_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430trl.values = true := by
  decide +kernel
theorem c2430trr_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430trr.values = true := by
  decide +kernel
theorem c2430tr_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212942) c2430trl c2430trr (by decide +kernel) c2430trl_closed c2430trr_closed
theorem c2430t_closed : every (GhostNGram.checkLocal c2430M c2430S 2) c2430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c2430tl c2430tr (by decide +kernel) c2430tl_closed c2430tr_closed
noncomputable def c2430 : VerifiedNonhalting4 := ⟨c2430M,
  GhostNGram.check_neverHalts c2430M c2430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2430t_closed)⟩
noncomputable def c2431M : Machine 4 := unpackMachine4 1033437357
noncomputable def c2431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3fd03ff4c0fd03fc7003d00ff4c03103cc40ff0000c033f003f3000f1
noncomputable def c2431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff30ff38c0f30cfccc0ce0cf383ff2cc0c833f20c0380fce
noncomputable def c2431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2431tl c2431tr
noncomputable def c2431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2431t⟩
theorem c2431tl_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431tl.values = true := by
  decide +kernel
theorem c2431tr_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431tr.values = true := by
  decide +kernel
theorem c2431t_closed : every (GhostNGram.checkLocal c2431M c2431S 2) c2431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2431tl c2431tr (by decide +kernel) c2431tl_closed c2431tr_closed
noncomputable def c2431 : VerifiedNonhalting4 := ⟨c2431M,
  GhostNGram.check_neverHalts c2431M c2431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2431t_closed)⟩
noncomputable def c2432M : Machine 4 := unpackMachine4 1033437377
noncomputable def c2432tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffd33ff4ccfdc00f4c0fd30ff4c031003c40ff0000c033f003f300ff1
noncomputable def c2432tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fcc3ff30ff38c0f30cfcc300e3033803f203cc80cf203fc833ce
noncomputable def c2432t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2432tl c2432tr
noncomputable def c2432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2432t⟩
theorem c2432tl_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432tl.values = true := by
  decide +kernel
theorem c2432tr_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432tr.values = true := by
  decide +kernel
theorem c2432t_closed : every (GhostNGram.checkLocal c2432M c2432S 2) c2432t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2432tl c2432tr (by decide +kernel) c2432tl_closed c2432tr_closed
noncomputable def c2432 : VerifiedNonhalting4 := ⟨c2432M,
  GhostNGram.check_neverHalts c2432M c2432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2432t_closed)⟩
noncomputable def c2433M : Machine 4 := unpackMachine4 1033437397
noncomputable def c2433tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30ff4c0fd333f4c03d03fc7003d33cf400f103f30c03103fc00030033c033f000f3003f1
noncomputable def c2433tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff30cfcc0ff30c3cc0f33303cc3cf30cf3830ce0f338300e33ff73032303383fce
noncomputable def c2433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2433tl c2433tr
noncomputable def c2433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c2433t⟩
theorem c2433tl_closed : every (GhostNGram.checkLocal c2433M c2433S 2) c2433tl.values = true := by
  decide +kernel
theorem c2433tr_closed : every (GhostNGram.checkLocal c2433M c2433S 2) c2433tr.values = true := by
  decide +kernel
theorem c2433t_closed : every (GhostNGram.checkLocal c2433M c2433S 2) c2433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2433tl c2433tr (by decide +kernel) c2433tl_closed c2433tr_closed
noncomputable def c2433 : VerifiedNonhalting4 := ⟨c2433M,
  GhostNGram.check_neverHalts c2433M c2433S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2433t_closed)⟩
noncomputable def c2434M : Machine 4 := unpackMachine4 1033437477
noncomputable def c2434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff40ff1c00f4c0fd03ff0c031000c033f003fc000f1
noncomputable def c2434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc0f30cfcc0ff33033833ce33ff730320c0383fce
noncomputable def c2434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2434tl c2434tr
noncomputable def c2434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2434t⟩
theorem c2434tl_closed : every (GhostNGram.checkLocal c2434M c2434S 2) c2434tl.values = true := by
  decide +kernel
theorem c2434tr_closed : every (GhostNGram.checkLocal c2434M c2434S 2) c2434tr.values = true := by
  decide +kernel
theorem c2434t_closed : every (GhostNGram.checkLocal c2434M c2434S 2) c2434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2434tl c2434tr (by decide +kernel) c2434tl_closed c2434tr_closed
noncomputable def c2434 : VerifiedNonhalting4 := ⟨c2434M,
  GhostNGram.check_neverHalts c2434M c2434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2434t_closed)⟩
noncomputable def c2435M : Machine 4 := unpackMachine4 1033437537
noncomputable def c2435tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff40ff1c00f4c0fd03ff0c031000c033f003fc000f1
noncomputable def c2435tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc0f30cfcc0ff33033833ce33ff730320c0383fce
noncomputable def c2435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2435tl c2435tr
noncomputable def c2435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2435t⟩
theorem c2435tl_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tl.values = true := by
  decide +kernel
theorem c2435tr_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435tr.values = true := by
  decide +kernel
theorem c2435t_closed : every (GhostNGram.checkLocal c2435M c2435S 2) c2435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2435tl c2435tr (by decide +kernel) c2435tl_closed c2435tr_closed
noncomputable def c2435 : VerifiedNonhalting4 := ⟨c2435M,
  GhostNGram.check_neverHalts c2435M c2435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2435t_closed)⟩
noncomputable def c2436M : Machine 4 := unpackMachine4 1033437557
noncomputable def c2436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff40ff1c00f4c0fd03ff0c031000c033f003fc000f1
noncomputable def c2436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc0f30cfcc0ff33033833ce33ff730320c0383fce
noncomputable def c2436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2436tl c2436tr
noncomputable def c2436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2436t⟩
theorem c2436tl_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436tl.values = true := by
  decide +kernel
theorem c2436tr_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436tr.values = true := by
  decide +kernel
theorem c2436t_closed : every (GhostNGram.checkLocal c2436M c2436S 2) c2436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2436tl c2436tr (by decide +kernel) c2436tl_closed c2436tr_closed
noncomputable def c2436 : VerifiedNonhalting4 := ⟨c2436M,
  GhostNGram.check_neverHalts c2436M c2436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2436t_closed)⟩
noncomputable def c2437M : Machine 4 := unpackMachine4 1033437577
noncomputable def c2437tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc3fd03ff40ff1c00f4c0fd03ff0c031000c033f003fc000f1
noncomputable def c2437tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc0f30cfcc0ff33033833cecc0c80ff20c0383fce
noncomputable def c2437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2437tl c2437tr
noncomputable def c2437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2437t⟩
theorem c2437tl_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tl.values = true := by
  decide +kernel
theorem c2437tr_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437tr.values = true := by
  decide +kernel
theorem c2437t_closed : every (GhostNGram.checkLocal c2437M c2437S 2) c2437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2437tl c2437tr (by decide +kernel) c2437tl_closed c2437tr_closed
noncomputable def c2437 : VerifiedNonhalting4 := ⟨c2437M,
  GhostNGram.check_neverHalts c2437M c2437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2437t_closed)⟩
noncomputable def c2438M : Machine 4 := unpackMachine4 1033437597
noncomputable def c2438tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30ff40ff1c00f4c0fd03ff0c031000c033f003fc000f1
noncomputable def c2438tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc0f30cfcc0ff33033833ce33ff730320c0383fce
noncomputable def c2438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2438tl c2438tr
noncomputable def c2438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2438t⟩
theorem c2438tl_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438tl.values = true := by
  decide +kernel
theorem c2438tr_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438tr.values = true := by
  decide +kernel
theorem c2438t_closed : every (GhostNGram.checkLocal c2438M c2438S 2) c2438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2438tl c2438tr (by decide +kernel) c2438tl_closed c2438tr_closed
noncomputable def c2438 : VerifiedNonhalting4 := ⟨c2438M,
  GhostNGram.check_neverHalts c2438M c2438S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2438t_closed)⟩
noncomputable def c2439M : Machine 4 := unpackMachine4 8777437217
noncomputable def c2439tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcff1c00f733f130fc433f103fc4c031003c43f30000c00f30cfcc00cf1
noncomputable def c2439tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff4cffd30ff433fdccff40cfd333f7cf3df00f4cf3d303f403fd
noncomputable def c2439tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2439tll c2439tlr
noncomputable def c2439trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0f30c3cc3fce0cf3b33cecff38f0cecf338c0ce0c0383f0ecc338fcce
noncomputable def c2439trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f3ccfcf03fcc3ff3cffcc03f30cfcf3cf33c3cc3cf33f3cf33f3
noncomputable def c2439tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209139) c2439trl c2439trr
noncomputable def c2439t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2439tl c2439tr
noncomputable def c2439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 5 3 2 0xfcc3300), c2439t⟩
theorem c2439tll_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439tll.values = true := by
  decide +kernel
theorem c2439tlr_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439tlr.values = true := by
  decide +kernel
theorem c2439tl_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2439tll c2439tlr (by decide +kernel) c2439tll_closed c2439tlr_closed
theorem c2439trl_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439trl.values = true := by
  decide +kernel
theorem c2439trr_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439trr.values = true := by
  decide +kernel
theorem c2439tr_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209139) c2439trl c2439trr (by decide +kernel) c2439trl_closed c2439trr_closed
theorem c2439t_closed : every (GhostNGram.checkLocal c2439M c2439S 2) c2439t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2439tl c2439tr (by decide +kernel) c2439tl_closed c2439tr_closed
noncomputable def c2439 : VerifiedNonhalting4 := ⟨c2439M,
  GhostNGram.check_neverHalts c2439M c2439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2439t_closed)⟩
noncomputable def c2440M : Machine 4 := unpackMachine4 21577437217
noncomputable def c2440tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff40ffdf00f4c0fd30ff433f103fc4c031000c00ff0003c7003d
noncomputable def c2440tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xffcc0fff3c3cc33f303fcc33ce0ff38c0cecc0c8300e3c338c0f3
noncomputable def c2440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c2440tl c2440tr
noncomputable def c2440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3300), c2440t⟩
theorem c2440tl_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440tl.values = true := by
  decide +kernel
theorem c2440tr_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440tr.values = true := by
  decide +kernel
theorem c2440t_closed : every (GhostNGram.checkLocal c2440M c2440S 2) c2440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c2440tl c2440tr (by decide +kernel) c2440tl_closed c2440tr_closed
noncomputable def c2440 : VerifiedNonhalting4 := ⟨c2440M,
  GhostNGram.check_neverHalts c2440M c2440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2440t_closed)⟩
noncomputable def c2441M : Machine 4 := unpackMachine4 8905437217
noncomputable def c2441tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc00f40cf130fc4cff1cfcc0c031000c00f300fcc000f1
noncomputable def c2441tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0e33ff730320c038ccfd33cf4c0fd033f4c3fd
noncomputable def c2441tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c2441tll c2441tlr
noncomputable def c2441trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf30c3cf30f30f3cf3fcecc33b3cceccf38c0f3
noncomputable def c2441trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf00f3cc3cf03f3c3ff30cfcf33f303fcf3ff3
noncomputable def c2441tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1011) c2441trl c2441trr
noncomputable def c2441t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c2441tl c2441tr
noncomputable def c2441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 4 3 2 0xcc3300), c2441t⟩
theorem c2441tll_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tll.values = true := by
  decide +kernel
theorem c2441tlr_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tlr.values = true := by
  decide +kernel
theorem c2441tl_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c2441tll c2441tlr (by decide +kernel) c2441tll_closed c2441tlr_closed
theorem c2441trl_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441trl.values = true := by
  decide +kernel
theorem c2441trr_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441trr.values = true := by
  decide +kernel
theorem c2441tr_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1011) c2441trl c2441trr (by decide +kernel) c2441trl_closed c2441trr_closed
theorem c2441t_closed : every (GhostNGram.checkLocal c2441M c2441S 2) c2441t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c2441tl c2441tr (by decide +kernel) c2441tl_closed c2441tr_closed
noncomputable def c2441 : VerifiedNonhalting4 := ⟨c2441M,
  GhostNGram.check_neverHalts c2441M c2441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2441t_closed)⟩
noncomputable def c2442M : Machine 4 := unpackMachine4 21705437217
noncomputable def c2442tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcffdc00f4c0fd30ff400f1000c00ff0300c40ff1
noncomputable def c2442tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ffc33f30ffcc3fce0c038c0ce0cf38c0f3
noncomputable def c2442t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2442tl c2442tr
noncomputable def c2442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2442t⟩
theorem c2442tl_closed : every (GhostNGram.checkLocal c2442M c2442S 2) c2442tl.values = true := by
  decide +kernel
theorem c2442tr_closed : every (GhostNGram.checkLocal c2442M c2442S 2) c2442tr.values = true := by
  decide +kernel
theorem c2442t_closed : every (GhostNGram.checkLocal c2442M c2442S 2) c2442t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2442tl c2442tr (by decide +kernel) c2442tl_closed c2442tr_closed
noncomputable def c2442 : VerifiedNonhalting4 := ⟨c2442M,
  GhostNGram.check_neverHalts c2442M c2442S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2442t_closed)⟩
noncomputable def c2443M : Machine 4 := unpackMachine4 1673445277
noncomputable def c2443tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ccf1c33c4ccf1f03c700f1303c40cf1300c7c330c00330330000c0033030cc000f1
noncomputable def c2443tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0cfc030cc0cffcc3b330e3cc3800c3cc03b30320c03bfcf1cf3c4fcf1000c8330e
noncomputable def c2443t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c2443tl c2443tr
noncomputable def c2443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2443t⟩
theorem c2443tl_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443tl.values = true := by
  decide +kernel
theorem c2443tr_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443tr.values = true := by
  decide +kernel
theorem c2443t_closed : every (GhostNGram.checkLocal c2443M c2443S 2) c2443t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c2443tl c2443tr (by decide +kernel) c2443tl_closed c2443tr_closed
noncomputable def c2443 : VerifiedNonhalting4 := ⟨c2443M,
  GhostNGram.check_neverHalts c2443M c2443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2443t_closed)⟩
noncomputable def c2444M : Machine 4 := unpackMachine4 1737445277
noncomputable def c2444tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3c4032ccc4f3103c4031c0c40cc00c000cc330331
noncomputable def c2444tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33cf3f3c0cfc33c3cf30380c333cbcf2003b0c3
noncomputable def c2444t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2444tl c2444tr
noncomputable def c2444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2444t⟩
theorem c2444tl_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tl.values = true := by
  decide +kernel
theorem c2444tr_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444tr.values = true := by
  decide +kernel
theorem c2444t_closed : every (GhostNGram.checkLocal c2444M c2444S 1) c2444t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2444tl c2444tr (by decide +kernel) c2444tl_closed c2444tr_closed
noncomputable def c2444 : VerifiedNonhalting4 := ⟨c2444M,
  GhostNGram.check_neverHalts c2444M c2444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2444t_closed)⟩
noncomputable def c2445M : Machine 4 := unpackMachine4 1801445277
noncomputable def c2445tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x63187566f459790007ba900187566f440c61d59bd101500000a06579000028100000000600a87000081cbc9c00020700000003281
noncomputable def c2445tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x65e403ab2e80002b34616bcae000247805400eacba43a00000e0a4e80000382bc987566f44a828000382bc8a0000e08002800040e
noncomputable def c2445tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2527082159057) c2445tll c2445tlr
noncomputable def c2445trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x932e03aa59a5792b3465e032e03aa5998cb80ea9669318acd197af262b3465e0018acd19780c62b3465e6318acd19799792b3465e
noncomputable def c2445trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f2b9d59a4b032e756692d8cb9d59a4b932e756692ca87000754365e4001dc5e5790007717000a756688ef270007543
noncomputable def c2445tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22548608791) c2445trl c2445trr
noncomputable def c2445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2575102291130) c2445tl c2445tr
noncomputable def c2445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x3ab203a80038000), (unpackWindows 16 3 5 0xbcaf265d8cb819795e4cbcaf27150ebc9926318c6018c001802a00028000), c2445t⟩
theorem c2445tll_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445tll.values = true := by
  decide +kernel
theorem c2445tlr_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445tlr.values = true := by
  decide +kernel
theorem c2445tl_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2527082159057) c2445tll c2445tlr (by decide +kernel) c2445tll_closed c2445tlr_closed
theorem c2445trl_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445trl.values = true := by
  decide +kernel
theorem c2445trr_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445trr.values = true := by
  decide +kernel
theorem c2445tr_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22548608791) c2445trl c2445trr (by decide +kernel) c2445trl_closed c2445trr_closed
theorem c2445t_closed : every (GhostNGram.checkLocal c2445M c2445S 2) c2445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2575102291130) c2445tl c2445tr (by decide +kernel) c2445tl_closed c2445tr_closed
noncomputable def c2445 : VerifiedNonhalting4 := ⟨c2445M,
  GhostNGram.check_neverHalts c2445M c2445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2445t_closed)⟩
noncomputable def c2446M : Machine 4 := unpackMachine4 1865445277
noncomputable def c2446tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d062b92764da18ae65d9368600077647418001dd936862b9276400187572b20006495cac800000000600a86000071c74180001c70006655cac8
noncomputable def c2446tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x63a1ccaafc41b4724abf163a1c92afc41b4732abf10000ae576c41b400eabf101500000a058e800002810000000ca058e800eabf1
noncomputable def c2446tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1994521155428) c2446tlll c2446tllr
noncomputable def c2446tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1d0bab92caada2eae672ab68b8007caa742e001f2ab68bab92caa000a00010390c7000081e740a0000e090c70000382831c0000e0a0c7000081e
noncomputable def c2446tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x431c757219800d9d5c4560037257115800de55c456831d25733290c7655ccca431c757332a0c71d5ccca431d257332a0c7655ccca
noncomputable def c2446tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1995997551786) c2446tlrl c2446tlrr
noncomputable def c2446tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 722225595266) c2446tll c2446tlr
noncomputable def c2446trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x2c95c9230037257248c0002b92617000a757248c00d9d5c923831d95721980540007617431d257219a0c7495c866431d95721998e80007617
noncomputable def c2446trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x63a1ccab8cd8e8724ae330151ccab8cc1b4732ae3363a003ab8cc054724ae330037957248c05400eae3306d003ab8cc1b4724ae33
noncomputable def c2446trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 777373987) c2446trll c2446trlr
noncomputable def c2446trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x831c757250f6862b9953b7418ae654ed0c71d5c943da18ae494edd062b9253bda18001d4edd06000753b2a18ae494eca862b9953b
noncomputable def c2446trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xae499bd8e8725965f06d1cce597d8e8733965f06d003e597d8e800f965f831d257250d0c7655c943831d957250c1b4725965f
noncomputable def c2446trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1153007208771) c2446trrl c2446trrr
noncomputable def c2446tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 723165148475) c2446trl c2446trr
noncomputable def c2446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2252472698982) c2446tl c2446tr
noncomputable def c2446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x32ae495c3ab8ae655c9732ae49403a80038000), (unpackWindows 11 3 5 0x6d8e8418e431ce833686150c06d002a00028000), c2446t⟩
theorem c2446tlll_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlll.values = true := by
  decide +kernel
theorem c2446tllr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tllr.values = true := by
  decide +kernel
theorem c2446tll_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1994521155428) c2446tlll c2446tllr (by decide +kernel) c2446tlll_closed c2446tllr_closed
theorem c2446tlrl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlrl.values = true := by
  decide +kernel
theorem c2446tlrr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlrr.values = true := by
  decide +kernel
theorem c2446tlr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1995997551786) c2446tlrl c2446tlrr (by decide +kernel) c2446tlrl_closed c2446tlrr_closed
theorem c2446tl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 722225595266) c2446tll c2446tlr (by decide +kernel) c2446tll_closed c2446tlr_closed
theorem c2446trll_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trll.values = true := by
  decide +kernel
theorem c2446trlr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trlr.values = true := by
  decide +kernel
theorem c2446trl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 777373987) c2446trll c2446trlr (by decide +kernel) c2446trll_closed c2446trlr_closed
theorem c2446trrl_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trrl.values = true := by
  decide +kernel
theorem c2446trrr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trrr.values = true := by
  decide +kernel
theorem c2446trr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1153007208771) c2446trrl c2446trrr (by decide +kernel) c2446trrl_closed c2446trrr_closed
theorem c2446tr_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 723165148475) c2446trl c2446trr (by decide +kernel) c2446trl_closed c2446trr_closed
theorem c2446t_closed : every (GhostNGram.checkLocal c2446M c2446S 2) c2446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2252472698982) c2446tl c2446tr (by decide +kernel) c2446tl_closed c2446tr_closed
noncomputable def c2446 : VerifiedNonhalting4 := ⟨c2446M,
  GhostNGram.check_neverHalts c2446M c2446S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2446t_closed)⟩
noncomputable def c2447M : Machine 4 := unpackMachine4 1673445297
noncomputable def c2447t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cff038c32303800333c40f1c3c400c00c3030c0c7cf1
noncomputable def c2447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2447t⟩
theorem c2447t_closed : every (GhostNGram.checkLocal c2447M c2447S 1) c2447t.values = true := by
  decide +kernel
noncomputable def c2447 : VerifiedNonhalting4 := ⟨c2447M,
  GhostNGram.check_neverHalts c2447M c2447S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2447t_closed)⟩
noncomputable def c2448M : Machine 4 := unpackMachine4 1801445297
noncomputable def c2448tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1003c700f1303c7030c000c3000c00c30c031
noncomputable def c2448tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33332c0cc8c3320cccb3032333c40032c00c80332
noncomputable def c2448tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c2448tll c2448tlr
noncomputable def c2448trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300c3ccc3800030030cc30ecc038030ec0c38330e
noncomputable def c2448trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcccf3033c0ccfc333c3cc30330f0cc33330f3cc3
noncomputable def c2448tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49347) c2448trl c2448trr
noncomputable def c2448t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2448tl c2448tr
noncomputable def c2448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 5 3 2 0x330ccc00), c2448t⟩
theorem c2448tll_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448tll.values = true := by
  decide +kernel
theorem c2448tlr_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448tlr.values = true := by
  decide +kernel
theorem c2448tl_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c2448tll c2448tlr (by decide +kernel) c2448tll_closed c2448tlr_closed
theorem c2448trl_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448trl.values = true := by
  decide +kernel
theorem c2448trr_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448trr.values = true := by
  decide +kernel
theorem c2448tr_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49347) c2448trl c2448trr (by decide +kernel) c2448trl_closed c2448trr_closed
theorem c2448t_closed : every (GhostNGram.checkLocal c2448M c2448S 2) c2448t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2448tl c2448tr (by decide +kernel) c2448tl_closed c2448tr_closed
noncomputable def c2448 : VerifiedNonhalting4 := ⟨c2448M,
  GhostNGram.check_neverHalts c2448M c2448S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2448t_closed)⟩
noncomputable def c2449M : Machine 4 := unpackMachine4 2441445297
noncomputable def c2449tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xba8a0000e08002800050e8520000ef4617500002810000000ca04aa28000382a41c96e6131d0a0009834001c96e6130aa7000081c0000000060290a0000180ba9c00020700550000281
noncomputable def c2449tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3a004b699e0e8012da6785d404b72ee1480000a27015404b72ee148373375f85d4001dc5d4e800004830154001dc5caa700096c2000a96e66aa90ba5b99aaba9c0025b080003733717
noncomputable def c2449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2820585555214) c2449tl c2449tr
noncomputable def c2449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x4b7204b40048000), (unpackWindows 13 3 5 0x521774290a420e801d0a41d7538aa7000e85d402a80028000), c2449t⟩
theorem c2449tl_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449tl.values = true := by
  decide +kernel
theorem c2449tr_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449tr.values = true := by
  decide +kernel
theorem c2449t_closed : every (GhostNGram.checkLocal c2449M c2449S 2) c2449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2820585555214) c2449tl c2449tr (by decide +kernel) c2449tl_closed c2449tr_closed
noncomputable def c2449 : VerifiedNonhalting4 := ⟨c2449M,
  GhostNGram.check_neverHalts c2449M c2449S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2449t_closed)⟩
noncomputable def c2450M : Machine 4 := unpackMachine4 2505445297
noncomputable def c2450tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0f130c8c0e0f3303100c000c03300f1
noncomputable def c2450tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3cff3c3cc3f3cfcc00f
noncomputable def c2450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c2450tl c2450tr
noncomputable def c2450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2450t⟩
theorem c2450tl_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tl.values = true := by
  decide +kernel
theorem c2450tr_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450tr.values = true := by
  decide +kernel
theorem c2450t_closed : every (GhostNGram.checkLocal c2450M c2450S 1) c2450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c2450tl c2450tr (by decide +kernel) c2450tl_closed c2450tr_closed
noncomputable def c2450 : VerifiedNonhalting4 := ⟨c2450M,
  GhostNGram.check_neverHalts c2450M c2450S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2450t_closed)⟩
noncomputable def c2451M : Machine 4 := unpackMachine4 1289445337
noncomputable def c2451t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33cc0ef3c4c32f0380f1c3c400c00c3030c0c4cf1
noncomputable def c2451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2451t⟩
theorem c2451t_closed : every (GhostNGram.checkLocal c2451M c2451S 1) c2451t.values = true := by
  decide +kernel
noncomputable def c2451 : VerifiedNonhalting4 := ⟨c2451M,
  GhostNGram.check_neverHalts c2451M c2451S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2451t_closed)⟩
noncomputable def c2452M : Machine 4 := unpackMachine4 1673445377
noncomputable def c2452tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300ccc3330030cc0c30c30cc00300c0c000c00330000330c0c
noncomputable def c2452tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30c80032300cb3032303c40cf1330c4c331003c4ccf1
noncomputable def c2452tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c2452tll c2452tlr
noncomputable def c2452trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf038300ecc0383c0eccccb30f20f0cb3c3230ccb3cf2
noncomputable def c2452trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f3c00cf3033ccccfcc30c3cc3ccc3800c30c30f3cc3
noncomputable def c2452tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13070) c2452trl c2452trr
noncomputable def c2452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52274) c2452tl c2452tr
noncomputable def c2452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 4 3 2 0xcc3300), c2452t⟩
theorem c2452tll_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452tll.values = true := by
  decide +kernel
theorem c2452tlr_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452tlr.values = true := by
  decide +kernel
theorem c2452tl_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c2452tll c2452tlr (by decide +kernel) c2452tll_closed c2452tlr_closed
theorem c2452trl_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452trl.values = true := by
  decide +kernel
theorem c2452trr_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452trr.values = true := by
  decide +kernel
theorem c2452tr_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13070) c2452trl c2452trr (by decide +kernel) c2452trl_closed c2452trr_closed
theorem c2452t_closed : every (GhostNGram.checkLocal c2452M c2452S 2) c2452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52274) c2452tl c2452tr (by decide +kernel) c2452tl_closed c2452tr_closed
noncomputable def c2452 : VerifiedNonhalting4 := ⟨c2452M,
  GhostNGram.check_neverHalts c2452M c2452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2452t_closed)⟩
noncomputable def c2453M : Machine 4 := unpackMachine4 1801445377
noncomputable def c2453tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x332cccb032c3c403230cb031ccc430c00c000c03300f1
noncomputable def c2453tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cf330c0cfc33cf0e030c30e33c8c0ecc3b0c3
noncomputable def c2453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3890) c2453tl c2453tr
noncomputable def c2453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2453t⟩
theorem c2453tl_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tl.values = true := by
  decide +kernel
theorem c2453tr_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453tr.values = true := by
  decide +kernel
theorem c2453t_closed : every (GhostNGram.checkLocal c2453M c2453S 1) c2453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3890) c2453tl c2453tr (by decide +kernel) c2453tl_closed c2453tr_closed
noncomputable def c2453 : VerifiedNonhalting4 := ⟨c2453M,
  GhostNGram.check_neverHalts c2453M c2453S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2453t_closed)⟩
noncomputable def c2454M : Machine 4 := unpackMachine4 1801445397
noncomputable def c2454tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcf2ccc8f3230c8032c0c833203c7031ccc430c00c000c03330f1
noncomputable def c2454tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f3cf033f0c3330f0cfcc0f0030c0cf0e0c3b30e000c0c3
noncomputable def c2454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2454tl c2454tr
noncomputable def c2454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2454t⟩
theorem c2454tl_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tl.values = true := by
  decide +kernel
theorem c2454tr_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454tr.values = true := by
  decide +kernel
theorem c2454t_closed : every (GhostNGram.checkLocal c2454M c2454S 1) c2454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2454tl c2454tr (by decide +kernel) c2454tl_closed c2454tr_closed
noncomputable def c2454 : VerifiedNonhalting4 := ⟨c2454M,
  GhostNGram.check_neverHalts c2454M c2454S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2454t_closed)⟩
noncomputable def c2455M : Machine 4 := unpackMachine4 2377445397
noncomputable def c2455t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf00ccc0ef03b033f3c70f133c703100c000c03c4c32
noncomputable def c2455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2455t⟩
theorem c2455t_closed : every (GhostNGram.checkLocal c2455M c2455S 1) c2455t.values = true := by
  decide +kernel
noncomputable def c2455 : VerifiedNonhalting4 := ⟨c2455M,
  GhostNGram.check_neverHalts c2455M c2455S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2455t_closed)⟩
noncomputable def c2456M : Machine 4 := unpackMachine4 2441445397
noncomputable def c2456tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c800f1cc0c80ccc000c3000c00330c031
noncomputable def c2456tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c0ff33033c033303fc8300e300cc03f3
noncomputable def c2456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3314) c2456tl c2456tr
noncomputable def c2456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 3 3 2 0x3300), c2456t⟩
theorem c2456tl_closed : every (GhostNGram.checkLocal c2456M c2456S 2) c2456tl.values = true := by
  decide +kernel
theorem c2456tr_closed : every (GhostNGram.checkLocal c2456M c2456S 2) c2456tr.values = true := by
  decide +kernel
theorem c2456t_closed : every (GhostNGram.checkLocal c2456M c2456S 2) c2456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3314) c2456tl c2456tr (by decide +kernel) c2456tl_closed c2456tr_closed
noncomputable def c2456 : VerifiedNonhalting4 := ⟨c2456M,
  GhostNGram.check_neverHalts c2456M c2456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2456t_closed)⟩
noncomputable def c2457M : Machine 4 := unpackMachine4 1545445577
noncomputable def c2457t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cfcf0cc0e0f0cfc303cb0f130cb03100c003c03c70f2
noncomputable def c2457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2457t⟩
theorem c2457t_closed : every (GhostNGram.checkLocal c2457M c2457S 1) c2457t.values = true := by
  decide +kernel
noncomputable def c2457 : VerifiedNonhalting4 := ⟨c2457M,
  GhostNGram.check_neverHalts c2457M c2457S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2457t_closed)⟩
noncomputable def c2458M : Machine 4 := unpackMachine4 2185445577
noncomputable def c2458tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc8cf2f3c80f2c3c4c32c3cb0310ff33fc03f003000f303cc3f00f1
noncomputable def c2458tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcfcf3cfcff33f0cf333c3cfffcf3f33fccc0e3fcbff20fcc0cf
noncomputable def c2458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c2458tl c2458tr
noncomputable def c2458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2458t⟩
theorem c2458tl_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tl.values = true := by
  decide +kernel
theorem c2458tr_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458tr.values = true := by
  decide +kernel
theorem c2458t_closed : every (GhostNGram.checkLocal c2458M c2458S 1) c2458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c2458tl c2458tr (by decide +kernel) c2458tl_closed c2458tr_closed
noncomputable def c2458 : VerifiedNonhalting4 := ⟨c2458M,
  GhostNGram.check_neverHalts c2458M c2458S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2458t_closed)⟩
noncomputable def c2459M : Machine 4 := unpackMachine4 1801445597
noncomputable def c2459t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cf0333cc0c30ccc8300e0330c00f1cc0c8033c000c3003c300c40332
noncomputable def c2459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c2459t⟩
theorem c2459t_closed : every (GhostNGram.checkLocal c2459M c2459S 2) c2459t.values = true := by
  decide +kernel
noncomputable def c2459 : VerifiedNonhalting4 := ⟨c2459M,
  GhostNGram.check_neverHalts c2459M c2459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2459t_closed)⟩
noncomputable def c2460M : Machine 4 := unpackMachine4 1865445597
noncomputable def c2460tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc0c8c0f1033c4ccf1c00f0c031000c00330c0cc000f1
noncomputable def c2460tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf3030c0c0f3303c3303cc038330eccc3b3303
noncomputable def c2460t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c2460tl c2460tr
noncomputable def c2460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c2460t⟩
theorem c2460tl_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460tl.values = true := by
  decide +kernel
theorem c2460tr_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460tr.values = true := by
  decide +kernel
theorem c2460t_closed : every (GhostNGram.checkLocal c2460M c2460S 2) c2460t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c2460tl c2460tr (by decide +kernel) c2460tl_closed c2460tr_closed
noncomputable def c2460 : VerifiedNonhalting4 := ⟨c2460M,
  GhostNGram.check_neverHalts c2460M c2460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2460t_closed)⟩
noncomputable def c2461M : Machine 4 := unpackMachine4 2441445597
noncomputable def c2461t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3033c0fcf303cc0ff20c0380ff3cc0c8c031003c403fc000c3003c03ff033f2
noncomputable def c2461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2461t⟩
theorem c2461t_closed : every (GhostNGram.checkLocal c2461M c2461S 2) c2461t.values = true := by
  decide +kernel
noncomputable def c2461 : VerifiedNonhalting4 := ⟨c2461M,
  GhostNGram.check_neverHalts c2461M c2461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2461t_closed)⟩
noncomputable def c2462M : Machine 4 := unpackMachine4 2953469217
noncomputable def c2462tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf1f3c40f10cc7331c3c7f3000c733000c03303cc3031
noncomputable def c2462tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf340323337ccd0f3730d033700dcfc400d0c370cd
noncomputable def c2462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2462tll c2462tlr
noncomputable def c2462trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e3c3bc0ec038c0e0c383f23fc80f20cc8f3233c800e
noncomputable def c2462trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f3cfcf0c0cfc33c0c3c30c3ce0338cce3f383c3
noncomputable def c2462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2462trl c2462trr
noncomputable def c2462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2462tl c2462tr
noncomputable def c2462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c2462t⟩
theorem c2462tll_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tll.values = true := by
  decide +kernel
theorem c2462tlr_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tlr.values = true := by
  decide +kernel
theorem c2462tl_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2462tll c2462tlr (by decide +kernel) c2462tll_closed c2462tlr_closed
theorem c2462trl_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462trl.values = true := by
  decide +kernel
theorem c2462trr_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462trr.values = true := by
  decide +kernel
theorem c2462tr_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2462trl c2462trr (by decide +kernel) c2462trl_closed c2462trr_closed
theorem c2462t_closed : every (GhostNGram.checkLocal c2462M c2462S 1) c2462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2462tl c2462tr (by decide +kernel) c2462tl_closed c2462tr_closed
noncomputable def c2462 : VerifiedNonhalting4 := ⟨c2462M,
  GhostNGram.check_neverHalts c2462M c2462S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2462t_closed)⟩
noncomputable def c2463M : Machine 4 := unpackMachine4 3593469217
noncomputable def c2463tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c4ff000c03f0cfc3ff0
noncomputable def c2463tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340cdc33400dcfc4ff1ffc700d
noncomputable def c2463tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c2463tll c2463tlr
noncomputable def c2463trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce30380cec338c323f37fcd00c800e
noncomputable def c2463trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc33f0f3033ffce0f3b3ce3f380f3
noncomputable def c2463tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2463trl c2463trr
noncomputable def c2463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c2463tl c2463tr
noncomputable def c2463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c2463t⟩
theorem c2463tll_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tll.values = true := by
  decide +kernel
theorem c2463tlr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tlr.values = true := by
  decide +kernel
theorem c2463tl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c2463tll c2463tlr (by decide +kernel) c2463tll_closed c2463tlr_closed
theorem c2463trl_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463trl.values = true := by
  decide +kernel
theorem c2463trr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463trr.values = true := by
  decide +kernel
theorem c2463tr_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2463trl c2463trr (by decide +kernel) c2463trl_closed c2463trr_closed
theorem c2463t_closed : every (GhostNGram.checkLocal c2463M c2463S 1) c2463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c2463tl c2463tr (by decide +kernel) c2463tl_closed c2463tr_closed
noncomputable def c2463 : VerifiedNonhalting4 := ⟨c2463M,
  GhostNGram.check_neverHalts c2463M c2463S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2463t_closed)⟩
noncomputable def c2464M : Machine 4 := unpackMachine4 2569493217
noncomputable def c2464t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfc33cc0e0034c32f03b0f133c703100c303003c7cf1
noncomputable def c2464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2464t⟩
theorem c2464t_closed : every (GhostNGram.checkLocal c2464M c2464S 1) c2464t.values = true := by
  decide +kernel
noncomputable def c2464 : VerifiedNonhalting4 := ⟨c2464M,
  GhostNGram.check_neverHalts c2464M c2464S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2464t_closed)⟩
noncomputable def c2465M : Machine 4 := unpackMachine4 2953517217
noncomputable def c2465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcdc03370c0d003c7000dc0c34c031330c40c30000c030300f0c0c331
noncomputable def c2465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3333cc3cf00c0cc3033033c3c0e3000f30f2cf0cb33320c038cc03
noncomputable def c2465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c2465tl c2465tr
noncomputable def c2465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 3 3 2 0x3300), c2465t⟩
theorem c2465tl_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tl.values = true := by
  decide +kernel
theorem c2465tr_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465tr.values = true := by
  decide +kernel
theorem c2465t_closed : every (GhostNGram.checkLocal c2465M c2465S 2) c2465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c2465tl c2465tr (by decide +kernel) c2465tl_closed c2465tr_closed
noncomputable def c2465 : VerifiedNonhalting4 := ⟨c2465M,
  GhostNGram.check_neverHalts c2465M c2465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2465t_closed)⟩
noncomputable def c2466M : Machine 4 := unpackMachine4 5513445217
noncomputable def c2466t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f0cf000cc0ef03800ff3c70f133c703100c303003c4c32
noncomputable def c2466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2466t⟩
theorem c2466t_closed : every (GhostNGram.checkLocal c2466M c2466S 1) c2466t.values = true := by
  decide +kernel
noncomputable def c2466 : VerifiedNonhalting4 := ⟨c2466M,
  GhostNGram.check_neverHalts c2466M c2466S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2466t_closed)⟩
noncomputable def c2467M : Machine 4 := unpackMachine4 5641445217
noncomputable def c2467tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcf2303b33230c83323ccb0f100cb33100c303103c7032
noncomputable def c2467tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfcf3c0cf003c30fc33c0c3c30c003cc38f0e0c0ccc3
noncomputable def c2467t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2467tl c2467tr
noncomputable def c2467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0x3c0), c2467t⟩
theorem c2467tl_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tl.values = true := by
  decide +kernel
theorem c2467tr_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467tr.values = true := by
  decide +kernel
theorem c2467t_closed : every (GhostNGram.checkLocal c2467M c2467S 1) c2467t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2467tl c2467tr (by decide +kernel) c2467tl_closed c2467tr_closed
noncomputable def c2467 : VerifiedNonhalting4 := ⟨c2467M,
  GhostNGram.check_neverHalts c2467M c2467S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2467t_closed)⟩
noncomputable def c2468M : Machine 4 := unpackMachine4 5833493217
noncomputable def c2468tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf3c4ccf1f33c40cf1303c7c0f1c33c400f1f0cc0c031c0cc000300c0c0033030cc300f1
noncomputable def c2468tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3c0cfc003cc0cffcc3b330e3cc380033cc03b30320c03800cd3f3c7fcf1c0334330e
noncomputable def c2468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c2468tl c2468tr
noncomputable def c2468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2468t⟩
theorem c2468tl_closed : every (GhostNGram.checkLocal c2468M c2468S 2) c2468tl.values = true := by
  decide +kernel
theorem c2468tr_closed : every (GhostNGram.checkLocal c2468M c2468S 2) c2468tr.values = true := by
  decide +kernel
theorem c2468t_closed : every (GhostNGram.checkLocal c2468M c2468S 2) c2468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c2468tl c2468tr (by decide +kernel) c2468tl_closed c2468tr_closed
noncomputable def c2468 : VerifiedNonhalting4 := ⟨c2468M,
  GhostNGram.check_neverHalts c2468M c2468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2468t_closed)⟩
noncomputable def c2469M : Machine 4 := unpackMachine4 5833501217
noncomputable def c2469tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3340f1c3c40cd0cc733100c0c30c0c4f31
noncomputable def c2469tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f3f0cf0f3f3cf00cc00f33cbcf230380cf
noncomputable def c2469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3122) c2469tl c2469tr
noncomputable def c2469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2469t⟩
theorem c2469tl_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tl.values = true := by
  decide +kernel
theorem c2469tr_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469tr.values = true := by
  decide +kernel
theorem c2469t_closed : every (GhostNGram.checkLocal c2469M c2469S 1) c2469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3122) c2469tl c2469tr (by decide +kernel) c2469tl_closed c2469tr_closed
noncomputable def c2469 : VerifiedNonhalting4 := ⟨c2469M,
  GhostNGram.check_neverHalts c2469M c2469S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2469t_closed)⟩
noncomputable def c2470M : Machine 4 := unpackMachine4 5833573217
noncomputable def c2470tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x156d5a5400056356950000000ca04aa70077cc801540000a0400055a3281000adac6aa0002c6adaa82ab601c6aa000036ad18000000000601d24800018000011ab4600002c6b1aa8
noncomputable def c2470tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x154001dc5caa7000091f2ab601dd598002b6ad50e000b1ab54394e900004832a8a0000e095b500038dd015438d5bb405556358b5015556d62d40550e358b501543be76e4002800050e
noncomputable def c2470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1436935011237) c2470tl c2470tr
noncomputable def c2470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1deb1a8e35ab6b1ac5b5880718d5adab40018000), (unpackWindows 6 3 5 0xaada9d22a9c02a80028000), c2470t⟩
theorem c2470tl_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tl.values = true := by
  decide +kernel
theorem c2470tr_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470tr.values = true := by
  decide +kernel
theorem c2470t_closed : every (GhostNGram.checkLocal c2470M c2470S 2) c2470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1436935011237) c2470tl c2470tr (by decide +kernel) c2470tl_closed c2470tr_closed
noncomputable def c2470 : VerifiedNonhalting4 := ⟨c2470M,
  GhostNGram.check_neverHalts c2470M c2470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2470t_closed)⟩
noncomputable def c2471M : Machine 4 := unpackMachine4 5833581217
noncomputable def c2471tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff1ffc7cf10fc73f103c70f100c0c30c0c4cf1
noncomputable def c2471tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfc33fcce00cc00f303bc0e03f70fd30c8cce
noncomputable def c2471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12349) c2471tl c2471tr
noncomputable def c2471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2471t⟩
theorem c2471tl_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tl.values = true := by
  decide +kernel
theorem c2471tr_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471tr.values = true := by
  decide +kernel
theorem c2471t_closed : every (GhostNGram.checkLocal c2471M c2471S 1) c2471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12349) c2471tl c2471tr (by decide +kernel) c2471tl_closed c2471tr_closed
noncomputable def c2471 : VerifiedNonhalting4 := ⟨c2471M,
  GhostNGram.check_neverHalts c2471M c2471S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2471t_closed)⟩
noncomputable def c2472M : Machine 4 := unpackMachine4 6153453217
noncomputable def c2472tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff1c3c43f1cfc703100c00f0c3c00f1
noncomputable def c2472tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf00cc00f033cccec034c32303bcce
noncomputable def c2472t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c2472tl c2472tr
noncomputable def c2472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2472t⟩
theorem c2472tl_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tl.values = true := by
  decide +kernel
theorem c2472tr_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472tr.values = true := by
  decide +kernel
theorem c2472t_closed : every (GhostNGram.checkLocal c2472M c2472S 1) c2472t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c2472tl c2472tr (by decide +kernel) c2472tl_closed c2472tr_closed
noncomputable def c2472 : VerifiedNonhalting4 := ⟨c2472M,
  GhostNGram.check_neverHalts c2472M c2472S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2472t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
