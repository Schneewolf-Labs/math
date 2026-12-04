import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part168
noncomputable def c427M : Machine 4 := unpackMachine4 1159437437
noncomputable def c427tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf3c030f0cc3c03cf000cc33330000c33030cf0c33f30
noncomputable def c427tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc4c031330c4c33100cf0c33ccffc0c03c330f0cf3c
noncomputable def c427tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209904) c427tlll c427tllr
noncomputable def c427tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3037000d300340c0d30fc4cff1303c40cf1333c4000d
noncomputable def c427tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd33c34c0cd333340f0d00c37030d30c370f0d
noncomputable def c427tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c427tlrl c427tlrr
noncomputable def c427tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c427tll c427tlr
noncomputable def c427trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30830c2cc3080cc2ccc0b3f0233f373002cf00800c2
noncomputable def c427trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0e0cc3b330e0fc383c0ecff08300ecc03b3c0e
noncomputable def c427trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c427trll c427trlr
noncomputable def c427trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0cf3fce000ccc0333333b3cce3033b30ce0333b33ce
noncomputable def c427trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f33ccccc0f330fccf3c33030cccc330f0cc3333
noncomputable def c427trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c427trrl c427trrr
noncomputable def c427tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 206) c427trl c427trr
noncomputable def c427t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c427tl c427tr
noncomputable def c427S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c427t⟩
theorem c427tlll_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tlll.values = true := by
  decide +kernel
theorem c427tllr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tllr.values = true := by
  decide +kernel
theorem c427tll_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209904) c427tlll c427tllr (by decide +kernel) c427tlll_closed c427tllr_closed
theorem c427tlrl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tlrl.values = true := by
  decide +kernel
theorem c427tlrr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tlrr.values = true := by
  decide +kernel
theorem c427tlr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c427tlrl c427tlrr (by decide +kernel) c427tlrl_closed c427tlrr_closed
theorem c427tl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c427tll c427tlr (by decide +kernel) c427tll_closed c427tlr_closed
theorem c427trll_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trll.values = true := by
  decide +kernel
theorem c427trlr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trlr.values = true := by
  decide +kernel
theorem c427trl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c427trll c427trlr (by decide +kernel) c427trll_closed c427trlr_closed
theorem c427trrl_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trrl.values = true := by
  decide +kernel
theorem c427trrr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trrr.values = true := by
  decide +kernel
theorem c427trr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c427trrl c427trrr (by decide +kernel) c427trrl_closed c427trrr_closed
theorem c427tr_closed : every (GhostNGram.checkLocal c427M c427S 2) c427tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 206) c427trl c427trr (by decide +kernel) c427trl_closed c427trr_closed
theorem c427t_closed : every (GhostNGram.checkLocal c427M c427S 2) c427t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c427tl c427tr (by decide +kernel) c427tl_closed c427tr_closed
noncomputable def c427 : VerifiedNonhalting4 := ⟨c427M,
  GhostNGram.check_neverHalts c427M c427S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c427t_closed)⟩
noncomputable def c428M : Machine 4 := unpackMachine4 135517437
noncomputable def c428t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf0cfc3303b0fd30083c3c3c703103c403c00c0c30c0f00fd
noncomputable def c428S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c428t⟩
theorem c428t_closed : every (GhostNGram.checkLocal c428M c428S 1) c428t.values = true := by
  decide +kernel
noncomputable def c428 : VerifiedNonhalting4 := ⟨c428M,
  GhostNGram.check_neverHalts c428M c428S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c428t_closed)⟩
noncomputable def c429M : Machine 4 := unpackMachine4 199517437
noncomputable def c429tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f1c3c403dc0f003100c0c3000f3031
noncomputable def c429tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0f0c30f0f3c3033b0ce300800e30380c3
noncomputable def c429t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c429tl c429tr
noncomputable def c429S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c429t⟩
theorem c429tl_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tl.values = true := by
  decide +kernel
theorem c429tr_closed : every (GhostNGram.checkLocal c429M c429S 1) c429tr.values = true := by
  decide +kernel
theorem c429t_closed : every (GhostNGram.checkLocal c429M c429S 1) c429t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c429tl c429tr (by decide +kernel) c429tl_closed c429tr_closed
noncomputable def c429 : VerifiedNonhalting4 := ⟨c429M,
  GhostNGram.check_neverHalts c429M c429S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c429t_closed)⟩
noncomputable def c430M : Machine 4 := unpackMachine4 391517437
noncomputable def c430tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33ff00cfc333f00ffc030f0000c3303003cc330f0
noncomputable def c430tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff1003c40cf130fc4cf3c00cf0c33c03cf0c031
noncomputable def c430tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49212) c430tll c430tlr
noncomputable def c430trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330cecc008300e0fc380ffd303f403fd30ff4cffd
noncomputable def c430trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcff0c0fc30ff0c33c3cff3830c3cc30f33c3
noncomputable def c430tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209870) c430trl c430trr
noncomputable def c430t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49213) c430tl c430tr
noncomputable def c430S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c430t⟩
theorem c430tll_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tll.values = true := by
  decide +kernel
theorem c430tlr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tlr.values = true := by
  decide +kernel
theorem c430tl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49212) c430tll c430tlr (by decide +kernel) c430tll_closed c430tlr_closed
theorem c430trl_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trl.values = true := by
  decide +kernel
theorem c430trr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430trr.values = true := by
  decide +kernel
theorem c430tr_closed : every (GhostNGram.checkLocal c430M c430S 2) c430tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209870) c430trl c430trr (by decide +kernel) c430trl_closed c430trr_closed
theorem c430t_closed : every (GhostNGram.checkLocal c430M c430S 2) c430t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49213) c430tl c430tr (by decide +kernel) c430tl_closed c430tr_closed
noncomputable def c430 : VerifiedNonhalting4 := ⟨c430M,
  GhostNGram.check_neverHalts c430M c430S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c430t_closed)⟩
noncomputable def c431M : Machine 4 := unpackMachine4 455517437
noncomputable def c431tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf31003c4c03100cf00f3c00cc433f00ffc030f0000c330300f3c0c03c
noncomputable def c431tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0c0fc30ff08300e0330c30c20f3080ffd303f403fdcc00833c2
noncomputable def c431t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3901) c431tl c431tr
noncomputable def c431S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c431t⟩
theorem c431tl_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tl.values = true := by
  decide +kernel
theorem c431tr_closed : every (GhostNGram.checkLocal c431M c431S 2) c431tr.values = true := by
  decide +kernel
theorem c431t_closed : every (GhostNGram.checkLocal c431M c431S 2) c431t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3901) c431tl c431tr (by decide +kernel) c431tl_closed c431tr_closed
noncomputable def c431 : VerifiedNonhalting4 := ⟨c431M,
  GhostNGram.check_neverHalts c431M c431S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c431t_closed)⟩
noncomputable def c432M : Machine 4 := unpackMachine4 519517437
noncomputable def c432t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33c30c33830c300c3b30020c0380f0e300f400f100fc4c03c000c33030300c4c0fd
noncomputable def c432S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c432t⟩
theorem c432t_closed : every (GhostNGram.checkLocal c432M c432S 2) c432t.values = true := by
  decide +kernel
noncomputable def c432 : VerifiedNonhalting4 := ⟨c432M,
  GhostNGram.check_neverHalts c432M c432S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c432t_closed)⟩
noncomputable def c433M : Machine 4 := unpackMachine4 839517437
noncomputable def c433tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f70f1c0f40fdc0f303100c0c3000f00f1
noncomputable def c433tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcc3f3cfccff3f338cf3303bc0e333bcf3
noncomputable def c433t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c433tl c433tr
noncomputable def c433S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c433t⟩
theorem c433tl_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tl.values = true := by
  decide +kernel
theorem c433tr_closed : every (GhostNGram.checkLocal c433M c433S 1) c433tr.values = true := by
  decide +kernel
theorem c433t_closed : every (GhostNGram.checkLocal c433M c433S 1) c433t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c433tl c433tr (by decide +kernel) c433tl_closed c433tr_closed
noncomputable def c433 : VerifiedNonhalting4 := ⟨c433M,
  GhostNGram.check_neverHalts c433M c433S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c433t_closed)⟩
noncomputable def c434M : Machine 4 := unpackMachine4 1095517437
noncomputable def c434tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30ff40ff1303f4c031000c33030300f000f1
noncomputable def c434tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc33ce33ff730020c0383fce
noncomputable def c434t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c434tl c434tr
noncomputable def c434S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c434t⟩
theorem c434tl_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tl.values = true := by
  decide +kernel
theorem c434tr_closed : every (GhostNGram.checkLocal c434M c434S 2) c434tr.values = true := by
  decide +kernel
theorem c434t_closed : every (GhostNGram.checkLocal c434M c434S 2) c434t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c434tl c434tr (by decide +kernel) c434tl_closed c434tr_closed
noncomputable def c434 : VerifiedNonhalting4 := ⟨c434M,
  GhostNGram.check_neverHalts c434M c434S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c434t_closed)⟩
noncomputable def c435M : Machine 4 := unpackMachine4 1159517437
noncomputable def c435tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c400f1300f00f3c33cf333f00ffc00f30000c330300cfc33ff0
noncomputable def c435tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xffdc3ff403fdc0ff4c3fd003f700fd30fc4cff1300f4c0fd
noncomputable def c435tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c435tll c435tlr
noncomputable def c435trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333ce03f3b30ce00f38c3cecff08300ecc0080fc20ff083f0e
noncomputable def c435trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcf33f303fcccff300fccc3f3cff3830f3cc3cc33f3
noncomputable def c435tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53198) c435trl c435trr
noncomputable def c435t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c435tl c435tr
noncomputable def c435S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c435t⟩
theorem c435tll_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tll.values = true := by
  decide +kernel
theorem c435tlr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tlr.values = true := by
  decide +kernel
theorem c435tl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c435tll c435tlr (by decide +kernel) c435tll_closed c435tlr_closed
theorem c435trl_closed : every (GhostNGram.checkLocal c435M c435S 2) c435trl.values = true := by
  decide +kernel
theorem c435trr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435trr.values = true := by
  decide +kernel
theorem c435tr_closed : every (GhostNGram.checkLocal c435M c435S 2) c435tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53198) c435trl c435trr (by decide +kernel) c435trl_closed c435trr_closed
theorem c435t_closed : every (GhostNGram.checkLocal c435M c435S 2) c435t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c435tl c435tr (by decide +kernel) c435tl_closed c435tr_closed
noncomputable def c435 : VerifiedNonhalting4 := ⟨c435M,
  GhostNGram.check_neverHalts c435M c435S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c435t_closed)⟩
noncomputable def c436M : Machine 4 := unpackMachine4 199437497
noncomputable def c436tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xccd00334c0cd033c400f1303c4ccf1300f03330cccc33030000c0303000cc0c031
noncomputable def c436tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc0f3303cc00c330eccc3803030c0380cc23330800c23000b30023030b300e
noncomputable def c436t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c436tl c436tr
noncomputable def c436S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c436t⟩
theorem c436tl_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tl.values = true := by
  decide +kernel
theorem c436tr_closed : every (GhostNGram.checkLocal c436M c436S 2) c436tr.values = true := by
  decide +kernel
theorem c436t_closed : every (GhostNGram.checkLocal c436M c436S 2) c436t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c436tl c436tr (by decide +kernel) c436tl_closed c436tr_closed
noncomputable def c436 : VerifiedNonhalting4 := ⟨c436M,
  GhostNGram.check_neverHalts c436M c436S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c436t_closed)⟩
noncomputable def c437M : Machine 4 := unpackMachine4 199493497
noncomputable def c437tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c400f10ffc33ff0300f033f0ccfc33030000c0303000fc00ff0
noncomputable def c437tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcecc00f30020c03833ce03ff4cffd003f4c0fd30ff4c002
noncomputable def c437t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c437tl c437tr
noncomputable def c437S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c437t⟩
theorem c437tl_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tl.values = true := by
  decide +kernel
theorem c437tr_closed : every (GhostNGram.checkLocal c437M c437S 2) c437tr.values = true := by
  decide +kernel
theorem c437t_closed : every (GhostNGram.checkLocal c437M c437S 2) c437t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c437tl c437tr (by decide +kernel) c437tl_closed c437tr_closed
noncomputable def c437 : VerifiedNonhalting4 := ⟨c437M,
  GhostNGram.check_neverHalts c437M c437S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c437t_closed)⟩
noncomputable def c438M : Machine 4 := unpackMachine4 199517497
noncomputable def c438tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f40f1c3c403dc0f003100c0c3000f3031
noncomputable def c438tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c33f0c0c3c30c3c3033b0ce300800e3038c03
noncomputable def c438t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c438tl c438tr
noncomputable def c438S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c438t⟩
theorem c438tl_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tl.values = true := by
  decide +kernel
theorem c438tr_closed : every (GhostNGram.checkLocal c438M c438S 1) c438tr.values = true := by
  decide +kernel
theorem c438t_closed : every (GhostNGram.checkLocal c438M c438S 1) c438t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c438tl c438tr (by decide +kernel) c438tl_closed c438tr_closed
noncomputable def c438 : VerifiedNonhalting4 := ⟨c438M,
  GhostNGram.check_neverHalts c438M c438S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c438t_closed)⟩
noncomputable def c439M : Machine 4 := unpackMachine4 455437497
noncomputable def c439t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc00f30030c0383002cc008000300034c031003c4c03c000c0003c000c4c00d
noncomputable def c439S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c439t⟩
theorem c439t_closed : every (GhostNGram.checkLocal c439M c439S 2) c439t.values = true := by
  decide +kernel
noncomputable def c439 : VerifiedNonhalting4 := ⟨c439M,
  GhostNGram.check_neverHalts c439M c439S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c439t_closed)⟩
noncomputable def c440M : Machine 4 := unpackMachine4 455493497
noncomputable def c440tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x300f4c031003c40ff103fc03ff0000c030f00cfc0c03c
noncomputable def c440tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330030c03833ce0ff38cffd00ff4c3fd03ff73002
noncomputable def c440t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c440tl c440tr
noncomputable def c440S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c440t⟩
theorem c440tl_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tl.values = true := by
  decide +kernel
theorem c440tr_closed : every (GhostNGram.checkLocal c440M c440S 2) c440tr.values = true := by
  decide +kernel
theorem c440t_closed : every (GhostNGram.checkLocal c440M c440S 2) c440t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c440tl c440tr (by decide +kernel) c440tl_closed c440tr_closed
noncomputable def c440 : VerifiedNonhalting4 := ⟨c440M,
  GhostNGram.check_neverHalts c440M c440S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c440t_closed)⟩
noncomputable def c441M : Machine 4 := unpackMachine4 455517497
noncomputable def c441t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf30c30c30330c300e0c3083cc2cc00c033d003c4c03d300c40030300f0033c00cc73002
noncomputable def c441S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 3 3 2 0x3300), c441t⟩
theorem c441t_closed : every (GhostNGram.checkLocal c441M c441S 2) c441t.values = true := by
  decide +kernel
noncomputable def c441 : VerifiedNonhalting4 := ⟨c441M,
  GhostNGram.check_neverHalts c441M c441S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c441t_closed)⟩
noncomputable def c442M : Machine 4 := unpackMachine4 4423365497
noncomputable def c442t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc03cc03003cc0e0008c02f038cf103c70f1c0f0030c0c003cc0c7cf1
noncomputable def c442S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c442t⟩
theorem c442t_closed : every (GhostNGram.checkLocal c442M c442S 1) c442t.values = true := by
  decide +kernel
noncomputable def c442 : VerifiedNonhalting4 := ⟨c442M,
  GhostNGram.check_neverHalts c442M c442S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c442t_closed)⟩
noncomputable def c443M : Machine 4 := unpackMachine4 10823365497
noncomputable def c443t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3003c3003cc008300ecc00c00f100008c03c000c0003c300c43002
noncomputable def c443S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 3 2 0x0), (unpackWindows 3 3 2 0x3300), c443t⟩
theorem c443t_closed : every (GhostNGram.checkLocal c443M c443S 2) c443t.values = true := by
  decide +kernel
noncomputable def c443 : VerifiedNonhalting4 := ⟨c443M,
  GhostNGram.check_neverHalts c443M c443S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c443t_closed)⟩
noncomputable def c444M : Machine 4 := unpackMachine4 22343365497
noncomputable def c444t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff03ff038c023038c0333c40f1c3c703c00c003cc0c7cf1
noncomputable def c444S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c444t⟩
theorem c444t_closed : every (GhostNGram.checkLocal c444M c444S 1) c444t.values = true := by
  decide +kernel
noncomputable def c444 : VerifiedNonhalting4 := ⟨c444M,
  GhostNGram.check_neverHalts c444M c444S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c444t_closed)⟩
noncomputable def c445M : Machine 4 := unpackMachine4 23623365497
noncomputable def c445tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc3080cc2cc0080cf1333c430c2003c4c33c300c4c03c000c0033000cf0c0f1
noncomputable def c445tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33f30cff3cc3cc30c3cc3300ff330ecc00f300ecf308300e0cc3830c3
noncomputable def c445t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c445tl c445tr
noncomputable def c445S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c445t⟩
theorem c445tl_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tl.values = true := by
  decide +kernel
theorem c445tr_closed : every (GhostNGram.checkLocal c445M c445S 2) c445tr.values = true := by
  decide +kernel
theorem c445t_closed : every (GhostNGram.checkLocal c445M c445S 2) c445t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c445tl c445tr (by decide +kernel) c445tl_closed c445tr_closed
noncomputable def c445 : VerifiedNonhalting4 := ⟨c445M,
  GhostNGram.check_neverHalts c445M c445S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c445t_closed)⟩
noncomputable def c446M : Machine 4 := unpackMachine4 711413497
noncomputable def c446tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c733c3cf3f3cc0f3c3c00c3c3000f033c
noncomputable def c446tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf330cfc3333ccc02c3c4ccdf334c0e
noncomputable def c446t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c446tl c446tr
noncomputable def c446S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c446t⟩
theorem c446tl_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tl.values = true := by
  decide +kernel
theorem c446tr_closed : every (GhostNGram.checkLocal c446M c446S 1) c446tr.values = true := by
  decide +kernel
theorem c446t_closed : every (GhostNGram.checkLocal c446M c446S 1) c446t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c446tl c446tr (by decide +kernel) c446tl_closed c446tr_closed
noncomputable def c446 : VerifiedNonhalting4 := ⟨c446M,
  GhostNGram.check_neverHalts c446M c446S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c446t_closed)⟩
noncomputable def c447M : Machine 4 := unpackMachine4 711421497
noncomputable def c447tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xada80038e0036a01c63800dac6388a8036b88e22a00028f126dc00018549a500004712694000000006010da800018001500019a500da8e388a8
noncomputable def c447tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x15001e14d4000614e28100011c29c540028f0aba101500000a040000003281036b18c63800dae2318e0036b1c46380000470a281
noncomputable def c447tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58668030176) c447tll c447tlr
noncomputable def c447trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xa0001038006e231c55001b1c47154a828000302015a01c71540068e31c55000118e14d400062385352a1a000f154006c631c55
noncomputable def c447trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1b88e2b2c0568078acb001a38e2b2c006c638acb000b1c2a4e8a868000a9b000a38e24a8002c63892a000b88e24a8006c70aacb
noncomputable def c447tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 24562338090) c447trl c447trr
noncomputable def c447t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 685999413) c447tl c447tr
noncomputable def c447S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xc47118e071c00788e2388c63188e3100e31c280018000), (unpackWindows 6 3 5 0xa8680ad001a02a00028000), c447t⟩
theorem c447tll_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tll.values = true := by
  decide +kernel
theorem c447tlr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tlr.values = true := by
  decide +kernel
theorem c447tl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58668030176) c447tll c447tlr (by decide +kernel) c447tll_closed c447tlr_closed
theorem c447trl_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trl.values = true := by
  decide +kernel
theorem c447trr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447trr.values = true := by
  decide +kernel
theorem c447tr_closed : every (GhostNGram.checkLocal c447M c447S 2) c447tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 24562338090) c447trl c447trr (by decide +kernel) c447trl_closed c447trr_closed
theorem c447t_closed : every (GhostNGram.checkLocal c447M c447S 2) c447t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 685999413) c447tl c447tr (by decide +kernel) c447tl_closed c447tr_closed
noncomputable def c447 : VerifiedNonhalting4 := ⟨c447M,
  GhostNGram.check_neverHalts c447M c447S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c447t_closed)⟩
noncomputable def c448M : Machine 4 := unpackMachine4 711429497
noncomputable def c448t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x330e30ccc0e3334c020c3b03103c403c00c3c30c0f30f1
noncomputable def c448S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c448t⟩
theorem c448t_closed : every (GhostNGram.checkLocal c448M c448S 1) c448t.values = true := by
  decide +kernel
noncomputable def c448 : VerifiedNonhalting4 := ⟨c448M,
  GhostNGram.check_neverHalts c448M c448S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c448t_closed)⟩
noncomputable def c449M : Machine 4 := unpackMachine4 711501497
noncomputable def c449tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xffc703dcfc7cf10fc4ff1c3c703103c403c00c3c30c0f0cf1
noncomputable def c449tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xff38c33f33bc0e3338fce3008ffdfff43fd33f7cfdcff4c0e
noncomputable def c449t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c449tl c449tr
noncomputable def c449S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c449t⟩
theorem c449tl_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tl.values = true := by
  decide +kernel
theorem c449tr_closed : every (GhostNGram.checkLocal c449M c449S 1) c449tr.values = true := by
  decide +kernel
theorem c449t_closed : every (GhostNGram.checkLocal c449M c449S 1) c449t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c449tl c449tr (by decide +kernel) c449tl_closed c449tr_closed
noncomputable def c449 : VerifiedNonhalting4 := ⟨c449M,
  GhostNGram.check_neverHalts c449M c449S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c449t_closed)⟩
noncomputable def c450M : Machine 4 := unpackMachine4 1095437497
noncomputable def c450tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccd033c4ccf13033400f1000c0c03c300c4c0f1
noncomputable def c450tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33333cc0cc03330cccc330ecc008300ecc03b330e
noncomputable def c450t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c450tl c450tr
noncomputable def c450S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c450t⟩
theorem c450tl_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tl.values = true := by
  decide +kernel
theorem c450tr_closed : every (GhostNGram.checkLocal c450M c450S 2) c450tr.values = true := by
  decide +kernel
theorem c450t_closed : every (GhostNGram.checkLocal c450M c450S 2) c450t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c450tl c450tr (by decide +kernel) c450tl_closed c450tr_closed
noncomputable def c450 : VerifiedNonhalting4 := ⟨c450M,
  GhostNGram.check_neverHalts c450M c450S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c450t_closed)⟩
noncomputable def c451M : Machine 4 := unpackMachine4 1095493497
noncomputable def c451tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fc4c031003c43ff0000c033f003fc0c03c
noncomputable def c451tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc0cc33ce0ff3b300230ff40ffd33ff4300e
noncomputable def c451t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c451tl c451tr
noncomputable def c451S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c451t⟩
theorem c451tl_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tl.values = true := by
  decide +kernel
theorem c451tr_closed : every (GhostNGram.checkLocal c451M c451S 2) c451tr.values = true := by
  decide +kernel
theorem c451t_closed : every (GhostNGram.checkLocal c451M c451S 2) c451t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c451tl c451tr (by decide +kernel) c451tl_closed c451tr_closed
noncomputable def c451 : VerifiedNonhalting4 := ⟨c451M,
  GhostNGram.check_neverHalts c451M c451S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c451t_closed)⟩
noncomputable def c452M : Machine 4 := unpackMachine4 1095517497
noncomputable def c452tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ff4c0fd30ff400f1000c0c03c300c40ff1
noncomputable def c452tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffcc33f303fcc3fcecc008300e0cf3b3033
noncomputable def c452t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c452tl c452tr
noncomputable def c452S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c452t⟩
theorem c452tl_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tl.values = true := by
  decide +kernel
theorem c452tr_closed : every (GhostNGram.checkLocal c452M c452S 2) c452tr.values = true := by
  decide +kernel
theorem c452t_closed : every (GhostNGram.checkLocal c452M c452S 2) c452t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c452tl c452tr (by decide +kernel) c452tl_closed c452tr_closed
noncomputable def c452 : VerifiedNonhalting4 := ⟨c452M,
  GhostNGram.check_neverHalts c452M c452S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c452t_closed)⟩
noncomputable def c453M : Machine 4 := unpackMachine4 1159397497
noncomputable def c453tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300c4c03cf00f0c330000c00330c0cc3c330
noncomputable def c453tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c4ccf1f33c40cf1c03c4c0f1f03c70cf1
noncomputable def c453tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c453tll c453tlr
noncomputable def c453tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcc0cfc0ce000cff30eccc38f30e3033b300ec0308300ecc008fcf1ff3c7000d00308330e
noncomputable def c453t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212209) c453tl c453tr
noncomputable def c453S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c453t⟩
theorem c453tll_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tll.values = true := by
  decide +kernel
theorem c453tlr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tlr.values = true := by
  decide +kernel
theorem c453tl_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c453tll c453tlr (by decide +kernel) c453tll_closed c453tlr_closed
theorem c453tr_closed : every (GhostNGram.checkLocal c453M c453S 2) c453tr.values = true := by
  decide +kernel
theorem c453t_closed : every (GhostNGram.checkLocal c453M c453S 2) c453t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212209) c453tl c453tr (by decide +kernel) c453tl_closed c453tr_closed
noncomputable def c453 : VerifiedNonhalting4 := ⟨c453M,
  GhostNGram.check_neverHalts c453M c453S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c453t_closed)⟩
noncomputable def c454M : Machine 4 := unpackMachine4 1159437497
noncomputable def c454tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf1300c400f1303c4033c000c00330300f0c33c
noncomputable def c454tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc30b30020c3080ccdc003400cdc03370ccd
noncomputable def c454tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52465) c454tll c454tlr
noncomputable def c454trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3b330e3033b300e0f30b3cc20c038330e
noncomputable def c454trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf3cf30f30f3ccc333300cf303300ccc30f3
noncomputable def c454tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50126) c454trl c454trr
noncomputable def c454t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3266) c454tl c454tr
noncomputable def c454S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c454t⟩
theorem c454tll_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tll.values = true := by
  decide +kernel
theorem c454tlr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tlr.values = true := by
  decide +kernel
theorem c454tl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52465) c454tll c454tlr (by decide +kernel) c454tll_closed c454tlr_closed
theorem c454trl_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trl.values = true := by
  decide +kernel
theorem c454trr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454trr.values = true := by
  decide +kernel
theorem c454tr_closed : every (GhostNGram.checkLocal c454M c454S 2) c454tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50126) c454trl c454trr (by decide +kernel) c454trl_closed c454trr_closed
theorem c454t_closed : every (GhostNGram.checkLocal c454M c454S 2) c454t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3266) c454tl c454tr (by decide +kernel) c454tl_closed c454tr_closed
noncomputable def c454 : VerifiedNonhalting4 := ⟨c454M,
  GhostNGram.check_neverHalts c454M c454S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c454t_closed)⟩
noncomputable def c455M : Machine 4 := unpackMachine4 1159517497
noncomputable def c455tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc00f4c03d033c4c3f133fc4cf3c300c4c03c000c00f3003cf000f1
noncomputable def c455tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33c2ccf0b0ffd33ff73002c0ff4c3fdc03f4c0fd00ff40ffd
noncomputable def c455tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c455tll c455tlr
noncomputable def c455trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f3b3fce30f3b33ce03f38c0cecc338300e0ff0b3fc20fc3803ce
noncomputable def c455trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3cffcf33f303fcccff300fccc3f3303cc30f3cc3cc33f3
noncomputable def c455tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208947) c455trl c455trr
noncomputable def c455t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4034) c455tl c455tr
noncomputable def c455S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xcc3300), c455t⟩
theorem c455tll_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tll.values = true := by
  decide +kernel
theorem c455tlr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tlr.values = true := by
  decide +kernel
theorem c455tl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c455tll c455tlr (by decide +kernel) c455tll_closed c455tlr_closed
theorem c455trl_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trl.values = true := by
  decide +kernel
theorem c455trr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455trr.values = true := by
  decide +kernel
theorem c455tr_closed : every (GhostNGram.checkLocal c455M c455S 2) c455tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208947) c455trl c455trr (by decide +kernel) c455trl_closed c455trr_closed
theorem c455t_closed : every (GhostNGram.checkLocal c455M c455S 2) c455t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4034) c455tl c455tr (by decide +kernel) c455tl_closed c455tr_closed
noncomputable def c455 : VerifiedNonhalting4 := ⟨c455M,
  GhostNGram.check_neverHalts c455M c455S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c455t_closed)⟩
noncomputable def c456M : Machine 4 := unpackMachine4 11463365497
noncomputable def c456tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30cc4cf3c300c4cc31030f0cc3c000c00c30300f0c33c
noncomputable def c456tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c2ccc083f02cfc080302003c73002cf0083302
noncomputable def c456tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c456tll c456tlr
noncomputable def c456trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f33cf0cc3333ccccc3c0eccf0b3fc20c03b3033
noncomputable def c456trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfcf0333ccccf30f3f3ff3cc3cf3cf3ccfccc0cf
noncomputable def c456tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212787) c456trl c456trr
noncomputable def c456t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c456tl c456tr
noncomputable def c456S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c456t⟩
theorem c456tll_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tll.values = true := by
  decide +kernel
theorem c456tlr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tlr.values = true := by
  decide +kernel
theorem c456tl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c456tll c456tlr (by decide +kernel) c456tll_closed c456tlr_closed
theorem c456trl_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trl.values = true := by
  decide +kernel
theorem c456trr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456trr.values = true := by
  decide +kernel
theorem c456tr_closed : every (GhostNGram.checkLocal c456M c456S 2) c456tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212787) c456trl c456trr (by decide +kernel) c456trl_closed c456trr_closed
theorem c456t_closed : every (GhostNGram.checkLocal c456M c456S 2) c456t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c456tl c456tr (by decide +kernel) c456tl_closed c456tr_closed
noncomputable def c456 : VerifiedNonhalting4 := ⟨c456M,
  GhostNGram.check_neverHalts c456M c456S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c456t_closed)⟩
noncomputable def c457M : Machine 4 := unpackMachine4 7687397537
noncomputable def c457tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c3fc300f0c0cc30f30c33c30fc0c330303c0c3c030000c0c0300c0c00c30
noncomputable def c457tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cf03f3c3f0f0cc3c0f0f00f3c0f330fccc0333030cc3c330cccc030f0
noncomputable def c457tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 816) c457tlll c457tllr
noncomputable def c457tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c331003c7cc31f00c4cc3130cc4c33cf0cf0cc3c300f3c03cf30f0c031
noncomputable def c457tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fcf1003373cf1f33c43cf13f3c7f0f1033c730f1f03c430f13c3c4ccf1
noncomputable def c457tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49393) c457tlrl c457tlrr
noncomputable def c457tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261360) c457tll c457tlr
noncomputable def c457trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf34c3cd3f3343ccdcf337fccd33337f0cd0333730cdf033430cd3c337cccd
noncomputable def c457trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf00efc038300ecc30b3cc2cc03b3002cf008f3cd0cf3733cdfcf373302
noncomputable def c457trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c457trll c457trlr
noncomputable def c457trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0fc303cc00f0003f000ff003f330e3cc3bfc0ecf038fc0e0cc3bf30e
noncomputable def c457trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccff333c0ccf3033fc0cfc333fc30f0033f030ff303c030f30c3f00cf
noncomputable def c457trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52239) c457trrl c457trrr
noncomputable def c457tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15374) c457trl c457trr
noncomputable def c457t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c457tl c457tr
noncomputable def c457S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 7 3 2 0x3f3f30fc300), c457t⟩
theorem c457tlll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlll.values = true := by
  decide +kernel
theorem c457tllr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tllr.values = true := by
  decide +kernel
theorem c457tll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 816) c457tlll c457tllr (by decide +kernel) c457tlll_closed c457tllr_closed
theorem c457tlrl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlrl.values = true := by
  decide +kernel
theorem c457tlrr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlrr.values = true := by
  decide +kernel
theorem c457tlr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49393) c457tlrl c457tlrr (by decide +kernel) c457tlrl_closed c457tlrr_closed
theorem c457tl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261360) c457tll c457tlr (by decide +kernel) c457tll_closed c457tlr_closed
theorem c457trll_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trll.values = true := by
  decide +kernel
theorem c457trlr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trlr.values = true := by
  decide +kernel
theorem c457trl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c457trll c457trlr (by decide +kernel) c457trll_closed c457trlr_closed
theorem c457trrl_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trrl.values = true := by
  decide +kernel
theorem c457trrr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trrr.values = true := by
  decide +kernel
theorem c457trr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52239) c457trrl c457trrr (by decide +kernel) c457trrl_closed c457trrr_closed
theorem c457tr_closed : every (GhostNGram.checkLocal c457M c457S 2) c457tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15374) c457trl c457trr (by decide +kernel) c457trl_closed c457trr_closed
theorem c457t_closed : every (GhostNGram.checkLocal c457M c457S 2) c457t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c457tl c457tr (by decide +kernel) c457tl_closed c457tr_closed
noncomputable def c457 : VerifiedNonhalting4 := ⟨c457M,
  GhostNGram.check_neverHalts c457M c457S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c457t_closed)⟩
noncomputable def c458M : Machine 4 := unpackMachine4 10247397537
noncomputable def c458tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc331003c4c33c300c4cc310f3c0c03c000c00c300c3c0cc3c
noncomputable def c458tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333c300e0f03800cfccc0b30c2cc00b3c0200c0b3cc2
noncomputable def c458t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c458tl c458tr
noncomputable def c458S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x330ccc00), (unpackWindows 3 3 2 0x3300), c458t⟩
theorem c458tl_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tl.values = true := by
  decide +kernel
theorem c458tr_closed : every (GhostNGram.checkLocal c458M c458S 2) c458tr.values = true := by
  decide +kernel
theorem c458t_closed : every (GhostNGram.checkLocal c458M c458S 2) c458t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c458tl c458tr (by decide +kernel) c458tl_closed c458tr_closed
noncomputable def c458 : VerifiedNonhalting4 := ⟨c458M,
  GhostNGram.check_neverHalts c458M c458S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c458t_closed)⟩
noncomputable def c459M : Machine 4 := unpackMachine4 14087397537
noncomputable def c459tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcfc333f0c0fc0c3f0f0fc0f0f0fc3c030f0000c03030cc3c003f0
noncomputable def c459tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03cf00f33ff03ffc3fff033fc3cff0fcfc00ff0c3fc03ff0
noncomputable def c459tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c459tlll c459tllr
noncomputable def c459tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0ff033fc00ff303fc30ff3c0fc0c3f300fccc0f000fc303f330fc
noncomputable def c459tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1c3fc4c031003c700f1f3ff03ffc03ff30ffc33ff33ffc
noncomputable def c459tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209916) c459tlrl c459tlrr
noncomputable def c459tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12348) c459tll c459tlr
noncomputable def c459trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0f34c3cd30337c0cd00f37fff1003373ff1f3fc43ff13ffc700cd
noncomputable def c459trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fcd3ff34cfcdf3f343fcdfcf340fcd0cf3733cd3cf370fcd
noncomputable def c459trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c459trll c459trlr
noncomputable def c459trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xff003fcff38ffcefff38f3cefcf3833cecc008300eccf383fce
noncomputable def c459trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffff3fffc3ff03fff0fff00fff03ffc03fcc0fff03fcc3ff
noncomputable def c459trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 255) c459trrl c459trrr
noncomputable def c459tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262093) c459trl c459trr
noncomputable def c459t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c459tl c459tr
noncomputable def c459S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c459t⟩
theorem c459tlll_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlll.values = true := by
  decide +kernel
theorem c459tllr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tllr.values = true := by
  decide +kernel
theorem c459tll_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c459tlll c459tllr (by decide +kernel) c459tlll_closed c459tllr_closed
theorem c459tlrl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlrl.values = true := by
  decide +kernel
theorem c459tlrr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlrr.values = true := by
  decide +kernel
theorem c459tlr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209916) c459tlrl c459tlrr (by decide +kernel) c459tlrl_closed c459tlrr_closed
theorem c459tl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12348) c459tll c459tlr (by decide +kernel) c459tll_closed c459tlr_closed
theorem c459trll_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trll.values = true := by
  decide +kernel
theorem c459trlr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trlr.values = true := by
  decide +kernel
theorem c459trl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c459trll c459trlr (by decide +kernel) c459trll_closed c459trlr_closed
theorem c459trrl_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trrl.values = true := by
  decide +kernel
theorem c459trrr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trrr.values = true := by
  decide +kernel
theorem c459trr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 255) c459trrl c459trrr (by decide +kernel) c459trrl_closed c459trrr_closed
theorem c459tr_closed : every (GhostNGram.checkLocal c459M c459S 2) c459tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262093) c459trl c459trr (by decide +kernel) c459trl_closed c459trr_closed
theorem c459t_closed : every (GhostNGram.checkLocal c459M c459S 2) c459t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c459tl c459tr (by decide +kernel) c459tl_closed c459tr_closed
noncomputable def c459 : VerifiedNonhalting4 := ⟨c459M,
  GhostNGram.check_neverHalts c459M c459S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c459t_closed)⟩
noncomputable def c460M : Machine 4 := unpackMachine4 16647397537
noncomputable def c460t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff00f3730020c038c031000c030f0300f000f1
noncomputable def c460S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c460t⟩
theorem c460t_closed : every (GhostNGram.checkLocal c460M c460S 2) c460t.values = true := by
  decide +kernel
noncomputable def c460 : VerifiedNonhalting4 := ⟨c460M,
  GhostNGram.check_neverHalts c460M c460S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c460t_closed)⟩
noncomputable def c461M : Machine 4 := unpackMachine4 135437537
noncomputable def c461t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x300303c0c300e00f3730020c33800f100fc4c03c000c030f0300c4c00d
noncomputable def c461S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c461t⟩
theorem c461t_closed : every (GhostNGram.checkLocal c461M c461S 2) c461t.values = true := by
  decide +kernel
noncomputable def c461 : VerifiedNonhalting4 := ⟨c461M,
  GhostNGram.check_neverHalts c461M c461S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c461t_closed)⟩
noncomputable def c462M : Machine 4 := unpackMachine4 199437537
noncomputable def c462tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3000cc03330cccc03c30000c03030cc0c33c30
noncomputable def c462tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30cf0c03c330f03cf0cfcc030f0cc3c33cf0
noncomputable def c462tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16176) c462tlll c462tllr
noncomputable def c462tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3f1303c40cf1333c4cf31300c4cc3130cc400f1
noncomputable def c462tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf340ccd3333400cd33034c30d33c34c0cd
noncomputable def c462tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49165) c462tlrl c462tlrr
noncomputable def c462tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53052) c462tll c462tlr
noncomputable def c462trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc2ccc08cf02cfc0b3c023000b300233008c302
noncomputable def c462trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc038c3c2ccf0b3cc2cc3080cc23330803c2
noncomputable def c462trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49346) c462trll c462trlr
noncomputable def c462trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3003cfc3b30cecf33b330e0f03b3c0e0cc383f0e
noncomputable def c462trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0c0f030fc0c33030f00f3c0300c0f3303
noncomputable def c462trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208899) c462trrl c462trrr
noncomputable def c462tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208910) c462trl c462trr
noncomputable def c462t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c462tl c462tr
noncomputable def c462S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c462t⟩
theorem c462tlll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlll.values = true := by
  decide +kernel
theorem c462tllr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tllr.values = true := by
  decide +kernel
theorem c462tll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16176) c462tlll c462tllr (by decide +kernel) c462tlll_closed c462tllr_closed
theorem c462tlrl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlrl.values = true := by
  decide +kernel
theorem c462tlrr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlrr.values = true := by
  decide +kernel
theorem c462tlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49165) c462tlrl c462tlrr (by decide +kernel) c462tlrl_closed c462tlrr_closed
theorem c462tl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53052) c462tll c462tlr (by decide +kernel) c462tll_closed c462tlr_closed
theorem c462trll_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trll.values = true := by
  decide +kernel
theorem c462trlr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trlr.values = true := by
  decide +kernel
theorem c462trl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49346) c462trll c462trlr (by decide +kernel) c462trll_closed c462trlr_closed
theorem c462trrl_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trrl.values = true := by
  decide +kernel
theorem c462trrr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trrr.values = true := by
  decide +kernel
theorem c462trr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208899) c462trrl c462trrr (by decide +kernel) c462trrl_closed c462trrr_closed
theorem c462tr_closed : every (GhostNGram.checkLocal c462M c462S 2) c462tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208910) c462trl c462trr (by decide +kernel) c462trl_closed c462trr_closed
theorem c462t_closed : every (GhostNGram.checkLocal c462M c462S 2) c462t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c462tl c462tr (by decide +kernel) c462tl_closed c462tr_closed
noncomputable def c462 : VerifiedNonhalting4 := ⟨c462M,
  GhostNGram.check_neverHalts c462M c462S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c462t_closed)⟩
noncomputable def c463M : Machine 4 := unpackMachine4 391437537
noncomputable def c463tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc31330f0cf3c300c43cf0000c00c300c3c0c03c
noncomputable def c463tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03ccf08300e0f03b3c02003c403cdcc00b3f02
noncomputable def c463t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53041) c463tl c463tr
noncomputable def c463S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c463t⟩
theorem c463tl_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tl.values = true := by
  decide +kernel
theorem c463tr_closed : every (GhostNGram.checkLocal c463M c463S 2) c463tr.values = true := by
  decide +kernel
theorem c463t_closed : every (GhostNGram.checkLocal c463M c463S 2) c463t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53041) c463tl c463tr (by decide +kernel) c463tl_closed c463tr_closed
noncomputable def c463 : VerifiedNonhalting4 := ⟨c463M,
  GhostNGram.check_neverHalts c463M c463S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c463t_closed)⟩
noncomputable def c464M : Machine 4 := unpackMachine4 455437537
noncomputable def c464tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3c300f00c3c330f03cf0000c000f00c3c0003c
noncomputable def c464tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3003403f100034cf31300c40c31330c400f1
noncomputable def c464tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49) c464tll c464tlr
noncomputable def c464trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfc0b3c020fc0b300233c3403cd0c0083c02
noncomputable def c464trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c30030f00c3cce0c0383c0e0c3380003
noncomputable def c464tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c464trl c464trr
noncomputable def c464t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c464tl c464tr
noncomputable def c464S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c464t⟩
theorem c464tll_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tll.values = true := by
  decide +kernel
theorem c464tlr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tlr.values = true := by
  decide +kernel
theorem c464tl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49) c464tll c464tlr (by decide +kernel) c464tll_closed c464tlr_closed
theorem c464trl_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trl.values = true := by
  decide +kernel
theorem c464trr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464trr.values = true := by
  decide +kernel
theorem c464tr_closed : every (GhostNGram.checkLocal c464M c464S 2) c464tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c464trl c464trr (by decide +kernel) c464trl_closed c464trr_closed
theorem c464t_closed : every (GhostNGram.checkLocal c464M c464S 2) c464t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c464tl c464tr (by decide +kernel) c464tl_closed c464tr_closed
noncomputable def c464 : VerifiedNonhalting4 := ⟨c464M,
  GhostNGram.check_neverHalts c464M c464S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c464t_closed)⟩
noncomputable def c465M : Machine 4 := unpackMachine4 519437537
noncomputable def c465tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcf3133cf0c031330c4c03c000c030f00f3c0cc3c
noncomputable def c465tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf03ccf08300e0f03b3c0200f3730020300b3f02
noncomputable def c465t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c465tl c465tr
noncomputable def c465S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c465t⟩
theorem c465tl_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tl.values = true := by
  decide +kernel
theorem c465tr_closed : every (GhostNGram.checkLocal c465M c465S 2) c465tr.values = true := by
  decide +kernel
theorem c465t_closed : every (GhostNGram.checkLocal c465M c465S 2) c465t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c465tl c465tr (by decide +kernel) c465tl_closed c465tr_closed
noncomputable def c465 : VerifiedNonhalting4 := ⟨c465M,
  GhostNGram.check_neverHalts c465M c465S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c465t_closed)⟩
noncomputable def c466M : Machine 4 := unpackMachine4 583437537
noncomputable def c466tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c4c031330c4cf31300f0cc3c000c030f00f3c0cf3c
noncomputable def c466tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf030f03800030300f33c2cc00b3c02cfc08300e
noncomputable def c466t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 973) c466tl c466tr
noncomputable def c466S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30fcc00), (unpackWindows 3 3 2 0x3300), c466t⟩
theorem c466tl_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tl.values = true := by
  decide +kernel
theorem c466tr_closed : every (GhostNGram.checkLocal c466M c466S 2) c466tr.values = true := by
  decide +kernel
theorem c466t_closed : every (GhostNGram.checkLocal c466M c466S 2) c466t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 973) c466tl c466tr (by decide +kernel) c466tl_closed c466tr_closed
noncomputable def c466 : VerifiedNonhalting4 := ⟨c466M,
  GhostNGram.check_neverHalts c466M c466S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c466t_closed)⟩
noncomputable def c467M : Machine 4 := unpackMachine4 711437537
noncomputable def c467t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0380f3300f340fcdcc008c03c300c433f0000c030f00ffc000f1
noncomputable def c467S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c467t⟩
theorem c467t_closed : every (GhostNGram.checkLocal c467M c467S 2) c467t.values = true := by
  decide +kernel
noncomputable def c467 : VerifiedNonhalting4 := ⟨c467M,
  GhostNGram.check_neverHalts c467M c467S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c467t_closed)⟩
noncomputable def c468M : Machine 4 := unpackMachine4 839437537
noncomputable def c468tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3c33cf0c33c330f03c3c0ccf003f0300f00cf0000c030f00f3c0303c
noncomputable def c468tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x30c34cf0d03fc4c00d33034cf31003c4cc31033f0c03130cc403f1
noncomputable def c468tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 252) c468tll c468tlr
noncomputable def c468trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc308f0c23cc0b3f023fc0b3c023f00b30023333403cd3c00b3302
noncomputable def c468trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcccc0f330cf3830330f0cc3c0e0c33b33c23f30833c20c0383cce
noncomputable def c468tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212162) c468trl c468trr
noncomputable def c468t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c468tl c468tr
noncomputable def c468S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c468t⟩
theorem c468tll_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tll.values = true := by
  decide +kernel
theorem c468tlr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tlr.values = true := by
  decide +kernel
theorem c468tl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 252) c468tll c468tlr (by decide +kernel) c468tll_closed c468tlr_closed
theorem c468trl_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trl.values = true := by
  decide +kernel
theorem c468trr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468trr.values = true := by
  decide +kernel
theorem c468tr_closed : every (GhostNGram.checkLocal c468M c468S 2) c468tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212162) c468trl c468trr (by decide +kernel) c468trl_closed c468trr_closed
theorem c468t_closed : every (GhostNGram.checkLocal c468M c468S 2) c468t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c468tl c468tr (by decide +kernel) c468tl_closed c468tr_closed
noncomputable def c468 : VerifiedNonhalting4 := ⟨c468M,
  GhostNGram.check_neverHalts c468M c468S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c468t_closed)⟩
noncomputable def c469M : Machine 4 := unpackMachine4 1031437537
noncomputable def c469tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0cc3c30cf0cf3c0f3c003f0000c030f0033c0c03c
noncomputable def c469tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc0d00fc40ff130034cf31300c4cc3130cc400f1
noncomputable def c469tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3324) c469tll c469tlr
noncomputable def c469trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf30b3302cfc0b30c200f37300233c34c0cd333373c02
noncomputable def c469trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf330c0cc3c330cccc3cce0c0383c0e0c33833ce
noncomputable def c469tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209858) c469trl c469trr
noncomputable def c469t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49933) c469tl c469tr
noncomputable def c469S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c469t⟩
theorem c469tll_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tll.values = true := by
  decide +kernel
theorem c469tlr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tlr.values = true := by
  decide +kernel
theorem c469tl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3324) c469tll c469tlr (by decide +kernel) c469tll_closed c469tlr_closed
theorem c469trl_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trl.values = true := by
  decide +kernel
theorem c469trr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469trr.values = true := by
  decide +kernel
theorem c469tr_closed : every (GhostNGram.checkLocal c469M c469S 2) c469tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209858) c469trl c469trr (by decide +kernel) c469trl_closed c469trr_closed
theorem c469t_closed : every (GhostNGram.checkLocal c469M c469S 2) c469t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49933) c469tl c469tr (by decide +kernel) c469tl_closed c469tr_closed
noncomputable def c469 : VerifiedNonhalting4 := ⟨c469M,
  GhostNGram.check_neverHalts c469M c469S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c469t_closed)⟩
noncomputable def c470M : Machine 4 := unpackMachine4 1095437537
noncomputable def c470tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc33133cc4c03130cf0cf3c330c73cf0300f330f0000c030f00f3c0cc3c
noncomputable def c470tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcccd00f34c0cd33c3400cd03334c00d33034ccf1303c40cf130fc4c30d
noncomputable def c470tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c470tll c470tlr
noncomputable def c470trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x330eccc383c0e0c03b300ecf03b30c2cf30b3302cc00b3c02cfc0b33c2
noncomputable def c470trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f33cfccf333300ccc333303ccf30330f0cf3ccecfc3b30ce0c0cf3c33
noncomputable def c470tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16142) c470trl c470trr
noncomputable def c470t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c470tl c470tr
noncomputable def c470S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c470t⟩
theorem c470tll_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tll.values = true := by
  decide +kernel
theorem c470tlr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tlr.values = true := by
  decide +kernel
theorem c470tl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c470tll c470tlr (by decide +kernel) c470tll_closed c470tlr_closed
theorem c470trl_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trl.values = true := by
  decide +kernel
theorem c470trr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470trr.values = true := by
  decide +kernel
theorem c470tr_closed : every (GhostNGram.checkLocal c470M c470S 2) c470tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16142) c470trl c470trr (by decide +kernel) c470trl_closed c470trr_closed
theorem c470t_closed : every (GhostNGram.checkLocal c470M c470S 2) c470t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c470tl c470tr (by decide +kernel) c470tl_closed c470tr_closed
noncomputable def c470 : VerifiedNonhalting4 := ⟨c470M,
  GhostNGram.check_neverHalts c470M c470S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c470t_closed)⟩
noncomputable def c471M : Machine 4 := unpackMachine4 1159437537
noncomputable def c471tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcc3c0f3c33cf0300f330f0000c003300c3c00cf0
noncomputable def c471tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x303c4cf31003c4cc3130cf0cf3c300c4c331
noncomputable def c471tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 828) c471tlll c471tllr
noncomputable def c471tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3034c00d03034000d333c403f130fc7000d
noncomputable def c471tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30f34cf0d00f340f0d00c37030d30c370f0d
noncomputable def c471tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52237) c471tlrl c471tlrr
noncomputable def c471tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c471tll c471tlr
noncomputable def c471trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333c2cc3080cc2cf30800c2cf00b3302cfc0830c2
noncomputable def c471trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3383f0ecfc38330ecc0383c0ecf03b330e
noncomputable def c471trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c471trll c471trlr
noncomputable def c471trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x300cf3cce000ccccce0c33b30ce033383cce
noncomputable def c471trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcfccc0f330fccc3c33cc0cc0c33330cf3c33
noncomputable def c471trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c471trrl c471trrr
noncomputable def c471tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c471trl c471trr
noncomputable def c471t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208898) c471tl c471tr
noncomputable def c471S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0xfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c471t⟩
theorem c471tlll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlll.values = true := by
  decide +kernel
theorem c471tllr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tllr.values = true := by
  decide +kernel
theorem c471tll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 828) c471tlll c471tllr (by decide +kernel) c471tlll_closed c471tllr_closed
theorem c471tlrl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlrl.values = true := by
  decide +kernel
theorem c471tlrr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlrr.values = true := by
  decide +kernel
theorem c471tlr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52237) c471tlrl c471tlrr (by decide +kernel) c471tlrl_closed c471tlrr_closed
theorem c471tl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c471tll c471tlr (by decide +kernel) c471tll_closed c471tlr_closed
theorem c471trll_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trll.values = true := by
  decide +kernel
theorem c471trlr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trlr.values = true := by
  decide +kernel
theorem c471trl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c471trll c471trlr (by decide +kernel) c471trll_closed c471trlr_closed
theorem c471trrl_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trrl.values = true := by
  decide +kernel
theorem c471trrr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trrr.values = true := by
  decide +kernel
theorem c471trr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c471trrl c471trrr (by decide +kernel) c471trrl_closed c471trrr_closed
theorem c471tr_closed : every (GhostNGram.checkLocal c471M c471S 2) c471tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c471trl c471trr (by decide +kernel) c471trl_closed c471trr_closed
theorem c471t_closed : every (GhostNGram.checkLocal c471M c471S 2) c471t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208898) c471tl c471tr (by decide +kernel) c471tl_closed c471tr_closed
noncomputable def c471 : VerifiedNonhalting4 := ⟨c471M,
  GhostNGram.check_neverHalts c471M c471S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c471t_closed)⟩
noncomputable def c472M : Machine 4 := unpackMachine4 1223437537
noncomputable def c472t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcc0ff30c0380f33033cc00f100f34c03c000c030f0300c73002
noncomputable def c472S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c472t⟩
theorem c472t_closed : every (GhostNGram.checkLocal c472M c472S 2) c472t.values = true := by
  decide +kernel
noncomputable def c472 : VerifiedNonhalting4 := ⟨c472M,
  GhostNGram.check_neverHalts c472M c472S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c472t_closed)⟩
noncomputable def c473M : Machine 4 := unpackMachine4 1287477537
noncomputable def c473t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30cf00ff730020c038c031000c030f0300f000f1
noncomputable def c473S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c473t⟩
theorem c473t_closed : every (GhostNGram.checkLocal c473M c473S 2) c473t.values = true := by
  decide +kernel
noncomputable def c473 : VerifiedNonhalting4 := ⟨c473M,
  GhostNGram.check_neverHalts c473M c473S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c473t_closed)⟩
noncomputable def c474M : Machine 4 := unpackMachine4 10247477537
noncomputable def c474t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33f30020c038030e300c400f1000c030f0300f003fd
noncomputable def c474S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c474t⟩
theorem c474t_closed : every (GhostNGram.checkLocal c474M c474S 2) c474t.values = true := by
  decide +kernel
noncomputable def c474 : VerifiedNonhalting4 := ⟨c474M,
  GhostNGram.check_neverHalts c474M c474S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c474t_closed)⟩
noncomputable def c475M : Machine 4 := unpackMachine4 14087477537
noncomputable def c475tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc3f330fccffc0c03c3c0f330f003fc3f030000c0f0300c3c03ff0
noncomputable def c475tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffc300c4cffc0fff33ffcccff0f3fc00ff0c3fc0cff00ffc
noncomputable def c475tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61692) c475tll c475tlr
noncomputable def c475trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcffdcc00803fd30ff40ffdcc3f4f0fd03fc4c0fd0c3f7f0fd
noncomputable def c475trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fffcffff30ff0cfff33ff3c0fff03f0cf383fcecc0fc30ff
noncomputable def c475tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12302) c475trl c475trr
noncomputable def c475t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c475tl c475tr
noncomputable def c475S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcfcc3300), c475t⟩
theorem c475tll_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tll.values = true := by
  decide +kernel
theorem c475tlr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tlr.values = true := by
  decide +kernel
theorem c475tl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61692) c475tll c475tlr (by decide +kernel) c475tll_closed c475tlr_closed
theorem c475trl_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trl.values = true := by
  decide +kernel
theorem c475trr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475trr.values = true := by
  decide +kernel
theorem c475tr_closed : every (GhostNGram.checkLocal c475M c475S 2) c475tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12302) c475trl c475trr (by decide +kernel) c475trl_closed c475trr_closed
theorem c475t_closed : every (GhostNGram.checkLocal c475M c475S 2) c475t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c475tl c475tr (by decide +kernel) c475tl_closed c475tr_closed
noncomputable def c475 : VerifiedNonhalting4 := ⟨c475M,
  GhostNGram.check_neverHalts c475M c475S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c475t_closed)⟩
noncomputable def c476M : Machine 4 := unpackMachine4 16647477537
noncomputable def c476tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff4c031f00c400f1fc3c0c03c000c030f03c3c3c03c
noncomputable def c476tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0fffc03830ff3c3fc300e3cff7f3fdcc008f00e
noncomputable def c476t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c476tl c476tr
noncomputable def c476S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 6 3 2 0xfcf0fc300), c476t⟩
theorem c476tl_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tl.values = true := by
  decide +kernel
theorem c476tr_closed : every (GhostNGram.checkLocal c476M c476S 2) c476tr.values = true := by
  decide +kernel
theorem c476t_closed : every (GhostNGram.checkLocal c476M c476S 2) c476t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c476tl c476tr (by decide +kernel) c476tl_closed c476tr_closed
noncomputable def c476 : VerifiedNonhalting4 := ⟨c476M,
  GhostNGram.check_neverHalts c476M c476S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c476t_closed)⟩
noncomputable def c477M : Machine 4 := unpackMachine4 20487477537
noncomputable def c477tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xc0fd003c40ff133ff0c3fc03ff0c031303f03ff0300f033f0000c030f003fc003fc
noncomputable def c477tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xffff3fff0cffc30ffcc3ff33ff0ff38300e0cf38cffd30ff40ffdcc00b303f
noncomputable def c477t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c477tl c477tr
noncomputable def c477S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c477t⟩
theorem c477tl_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tl.values = true := by
  decide +kernel
theorem c477tr_closed : every (GhostNGram.checkLocal c477M c477S 2) c477tr.values = true := by
  decide +kernel
theorem c477t_closed : every (GhostNGram.checkLocal c477M c477S 2) c477t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c477tl c477tr (by decide +kernel) c477tl_closed c477tr_closed
noncomputable def c477 : VerifiedNonhalting4 := ⟨c477M,
  GhostNGram.check_neverHalts c477M c477S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c477t_closed)⟩
noncomputable def c478M : Machine 4 := unpackMachine4 21767477537
noncomputable def c478t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff00ff730020c038c031000c030f0300f000f1
noncomputable def c478S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 3 3 2 0x3300), c478t⟩
theorem c478t_closed : every (GhostNGram.checkLocal c478M c478S 2) c478t.values = true := by
  decide +kernel
noncomputable def c478 : VerifiedNonhalting4 := ⟨c478M,
  GhostNGram.check_neverHalts c478M c478S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c478t_closed)⟩
noncomputable def c479M : Machine 4 := unpackMachine4 71517537
noncomputable def c479tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc031003c40ffc00ff0c3fc33ff03ff0300f033f0000c030f003fc0c0fc
noncomputable def c479tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c3fc30cf383fce0cf0ccffdcc008c3fd303f403fd03ff4300e
noncomputable def c479t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c479tl c479tr
noncomputable def c479S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c479t⟩
theorem c479tl_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tl.values = true := by
  decide +kernel
theorem c479tr_closed : every (GhostNGram.checkLocal c479M c479S 2) c479tr.values = true := by
  decide +kernel
theorem c479t_closed : every (GhostNGram.checkLocal c479M c479S 2) c479t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c479tl c479tr (by decide +kernel) c479tl_closed c479tr_closed
noncomputable def c479 : VerifiedNonhalting4 := ⟨c479M,
  GhostNGram.check_neverHalts c479M c479S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c479t_closed)⟩
noncomputable def c480M : Machine 4 := unpackMachine4 135517537
noncomputable def c480t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfc300ff730020c038c031000c030f0300f000f1
noncomputable def c480S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0x3300), c480t⟩
theorem c480t_closed : every (GhostNGram.checkLocal c480M c480S 2) c480t.values = true := by
  decide +kernel
noncomputable def c480 : VerifiedNonhalting4 := ⟨c480M,
  GhostNGram.check_neverHalts c480M c480S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c480t_closed)⟩
noncomputable def c481M : Machine 4 := unpackMachine4 199517537
noncomputable def c481tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x560000281ef7403473435aa00068dceea8001a3711ad00d1cd0000000006000560006894000a03472c35dd00d1cd0
noncomputable def c481tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x11ae9a39ee946a80019f1408a00d15e5023468e7ba75d600067c5000068e66575aa0000b99eea80002e67bd600067c5
noncomputable def c481tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c481tll c481tlr
noncomputable def c481trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x41a39a4e46b4001a8fb5dd0006a3eef74001a8f8002800060eef7a68e7ba4ac28000302d52e0000c0808d00d1a2e
noncomputable def c481trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x234033f54fbde80cfd33001068af54d1ae80cfd33d77a034599bbde80d166600011ccd00f5de80cfd33
noncomputable def c481tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1215073949286) c481trl c481trr
noncomputable def c481t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3701886656233) c481tl c481tr
noncomputable def c481S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x347203440030000), (unpackWindows 13 3 5 0x77bdd77a8d77bdd6bba46b4046bbaa6b54015800200028000), c481t⟩
theorem c481tll_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tll.values = true := by
  decide +kernel
theorem c481tlr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tlr.values = true := by
  decide +kernel
theorem c481tl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c481tll c481tlr (by decide +kernel) c481tll_closed c481tlr_closed
theorem c481trl_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trl.values = true := by
  decide +kernel
theorem c481trr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481trr.values = true := by
  decide +kernel
theorem c481tr_closed : every (GhostNGram.checkLocal c481M c481S 2) c481tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1215073949286) c481trl c481trr (by decide +kernel) c481trl_closed c481trr_closed
theorem c481t_closed : every (GhostNGram.checkLocal c481M c481S 2) c481t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3701886656233) c481tl c481tr (by decide +kernel) c481tl_closed c481tr_closed
noncomputable def c481 : VerifiedNonhalting4 := ⟨c481M,
  GhostNGram.check_neverHalts c481M c481S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c481t_closed)⟩
noncomputable def c482M : Machine 4 := unpackMachine4 391517537
noncomputable def c482tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf0cf3c300f0033c30cf00cf00f3c030f0000c00f30cc3c33cf0
noncomputable def c482tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f4ccfd300f4c33d33cf403f130fc40cf1003c4c0f1333c4cff1
noncomputable def c482tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49201) c482tll c482tlr
noncomputable def c482trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3383cce0fc3b3f0e0c33b300e0cc3b300230ff4cffd0c03b330e
noncomputable def c482trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fc3cff0c33c3ccf0c0fc3cc30c3cc3ccf3b3fce0c30f3cc3
noncomputable def c482tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212174) c482trl c482trr
noncomputable def c482t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c482tl c482tr
noncomputable def c482S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c482t⟩
theorem c482tll_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tll.values = true := by
  decide +kernel
theorem c482tlr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tlr.values = true := by
  decide +kernel
theorem c482tl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49201) c482tll c482tlr (by decide +kernel) c482tll_closed c482tlr_closed
theorem c482trl_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trl.values = true := by
  decide +kernel
theorem c482trr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482trr.values = true := by
  decide +kernel
theorem c482tr_closed : every (GhostNGram.checkLocal c482M c482S 2) c482tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212174) c482trl c482trr (by decide +kernel) c482trl_closed c482trr_closed
theorem c482t_closed : every (GhostNGram.checkLocal c482M c482S 2) c482t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c482tl c482tr (by decide +kernel) c482tl_closed c482tr_closed
noncomputable def c482 : VerifiedNonhalting4 := ⟨c482M,
  GhostNGram.check_neverHalts c482M c482S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c482t_closed)⟩
noncomputable def c483M : Machine 4 := unpackMachine4 455517537
noncomputable def c483tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcf4c33d00fc40f31003c4c03d300c4033c03cf00cf0000c030f0300f00331
noncomputable def c483tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cc303f0c30c30c3383cce0330c33c20ff0830c200ff730020f308300e
noncomputable def c483t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53053) c483tl c483tr
noncomputable def c483S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0x3300), c483t⟩
theorem c483tl_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tl.values = true := by
  decide +kernel
theorem c483tr_closed : every (GhostNGram.checkLocal c483M c483S 2) c483tr.values = true := by
  decide +kernel
theorem c483t_closed : every (GhostNGram.checkLocal c483M c483S 2) c483t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53053) c483tl c483tr (by decide +kernel) c483tl_closed c483tr_closed
noncomputable def c483 : VerifiedNonhalting4 := ⟨c483M,
  GhostNGram.check_neverHalts c483M c483S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c483t_closed)⟩
noncomputable def c484M : Machine 4 := unpackMachine4 519517537
noncomputable def c484tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33cc4cf3c300c4cc310f3c0c03c000c00c300c3c0cc3c
noncomputable def c484tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0f3fc20c0383c0e03c0b3f0200ff73002cf00b33c2
noncomputable def c484t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c484tl c484tr
noncomputable def c484S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c484t⟩
theorem c484tl_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tl.values = true := by
  decide +kernel
theorem c484tr_closed : every (GhostNGram.checkLocal c484M c484S 2) c484tr.values = true := by
  decide +kernel
theorem c484t_closed : every (GhostNGram.checkLocal c484M c484S 2) c484t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c484tl c484tr (by decide +kernel) c484tl_closed c484tr_closed
noncomputable def c484 : VerifiedNonhalting4 := ⟨c484M,
  GhostNGram.check_neverHalts c484M c484S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c484t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part168
